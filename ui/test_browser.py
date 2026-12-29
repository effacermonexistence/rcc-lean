#!/usr/bin/env python3
"""Offline browser regression for a directory containing the standalone RCC Control Lab."""
import argparse
import hashlib
import itertools
import json
import platform
from importlib.metadata import version
from pathlib import Path

from playwright.sync_api import sync_playwright

HTML = "RCC-Control-Lab.html"
# Immediate and indefinite signal counts, in examples.js order.
EXPECTED = [(1, 2), (1, None), (1, 1), (2, 2), (3, 3), (1, None)]
ORIGINAL_FAILURES = {"malformed_stale_editor", "ambiguous_sensor_view",
                     "pending_stale_receipt", "late_file_overwrite", "read_failure_stale_result"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def price(k):
    return (k - 1).bit_length() if k else None


def check_export(m, r, first, minimum):
    """Check the small UI fixtures independently using explicit post sets and maps."""
    sensors = {s["id"]: s["sensor"] for s in m["states"]}
    safe = {s["id"] for s in m["states"] if s["safe"]}
    actions = m["actions"]
    rules = {(s, c, a): outs for s, c, a, outs in m["rules"]}

    def mask(states):
        return sum(1 << i for i, s in enumerate(sensors) if s in states)

    assert (r["name"], r["initial"], r["states"], r["sensors"]) == (
        m["name"], mask(m["initial"]), len(sensors), len(set(sensors.values())))
    assert (r["firstK"], r["minK"], r["firstBits"], r["bits"]) == (
        first, minimum, price(first), price(minimum))

    # For each reachable policy row, require a total sensor-only encoder,
    # enabled safe action, exact per-observation successors, and closure.
    policy = {(p["id"], p["command"]): p for p in r["policy"]}
    assert len(policy) == len(r["policy"])
    reachable = [set(m["initial"])] if minimum else []
    for states in reachable:
        assert states <= safe
        for c in m["commands"]:
            row = policy[mask(states), c]
            assert set(row["states"]) == states
            assert [s["i"] for s in row["signals"]] == list(range(len(row["signals"])))
            assert len(row["signals"]) <= minimum
            used = set()
            for sig in row["signals"]:
                group = {x for x in states if sensors[x] in sig["sensor"]}
                assert group and group == set(sig["states"])
                assert {sensors[x] for x in group} == set(sig["sensor"])
                assert used.isdisjoint(group)
                used |= group
                post = {}
                for x in group:
                    outs = rules[x, c, sig["action"]]
                    assert outs
                    for y, obs, ok in outs:
                        assert ok and y in safe
                        post.setdefault(obs, set()).add(y)
                assert len(post) == len(sig["next"])
                for obs, ys in post.items():
                    successor, = (t for t in sig["next"] if t["observation"] == obs)
                    assert set(successor["states"]) == ys and successor["id"] == mask(ys)
                    if ys not in reachable:
                        reachable.append(ys)
    assert len(policy) == len(reachable) * len(m["commands"])

    if minimum == 1:
        assert r["lower"] is None
        return
    # Independent finite refutation: at each ranked node take the claimed
    # failing command, enumerate sensor->signal and signal->action maps.
    # Every map must block, violate a constraint or reach a smaller rank.
    lower = r["lower"]
    k = lower["k"]
    assert k == (minimum - 1 if minimum else r["sensors"])
    assert lower["possible"] is False
    ranks = {p["id"]: p["rank"] for p in lower["nodes"]}
    assert len(ranks) == len(lower["nodes"]) and r["initial"] in ranks
    for node in lower["nodes"]:
        states, rank, c = set(node["states"]), node["rank"], node["command"]
        assert states and states <= sensors.keys() and mask(states) == node["id"]
        if rank == 0:
            assert states - safe and set(node["unsafe"]) == states - safe
            continue
        assert rank > 0 and states <= safe and c in m["commands"]
        values = sorted({sensors[x] for x in states})
        for encoding in itertools.product(range(k), repeat=len(values)):
            enc = dict(zip(values, encoding))
            for dec in itertools.product(actions, repeat=k):
                post = {}
                failed = False
                for x in states:
                    signal = enc[sensors[x]]
                    outs = rules[x, c, dec[signal]]
                    if not outs or not all(ok for _, _, ok in outs):
                        failed = True
                        break
                    for y, obs, _ in outs:
                        post.setdefault((signal, obs), set()).add(y)
                assert failed or any(ranks.get(mask(ys), rank) < rank for ys in post.values())


def upload(page, name, data):
    with page.expect_file_chooser() as chosen:
        page.locator("#load").click()
    chosen.value.set_files({"name": name, "mimeType": "application/json", "buffer": data})


def download(page, button):
    with page.expect_download() as found:
        page.locator("#" + button).click()
    item = found.value
    assert item.suggested_filename == ("rcc-model.json" if button == "save" else "rcc-result.json")
    assert item.failure() is None
    return item.path().read_bytes()


def settle(page, m, minimum):
    page.wait_for_function("name => document.querySelector('.hero small')?.textContent === name",
                           arg=m["name"])
    assert not page.locator("#msg").text_content()
    assert page.locator(".big").text_content() == ("불가능" if not minimum else str(price(minimum)))
    assert ("보장 가능" if minimum else "보장 불가") in page.locator(".status").inner_text()
    assert json.loads(page.locator("#raw").input_value()) == m


def run_browser(browser, root, out, device, width, height, examples):
    mobile = device == "mobile"
    ctx = browser.new_context(viewport={"width": width, "height": height}, is_mobile=mobile,
                              has_touch=mobile, offline=True, accept_downloads=True)
    page = ctx.new_page()
    page.set_default_timeout(8000)
    errors, external = [], []
    page.on("pageerror", lambda err: errors.append(type(err).__name__))
    page.on("request", lambda request: external.append(request.method)
            if request.url.startswith(("http:", "https:")) else None)
    page.goto((root / HTML).as_uri())
    settle(page, examples[0], 2)
    result = {"device": device, "viewport": [width, height], "mobile_emulation": mobile,
              "examples": [], "probes": {}, "failed": []}

    def record(name, passed, **details):
        result["probes"][name] = {"pass": passed, **details}
        if not passed:
            result["failed"].append(name)

    def screenshot(name):
        file = out / f"{device}-{name}.png"
        page.screenshot(path=str(file), full_page=True)
        result.setdefault("images", {})[file.name] = digest(file)

    def check_layout():
        assert page.evaluate("""() => {
          const full = document.documentElement.scrollWidth;
          const main = document.querySelector('article').getBoundingClientRect();
          const left = document.querySelector('aside').getBoundingClientRect();
          return full <= innerWidth && (innerWidth <= 760 ? main.top >= left.bottom :
                                                         main.left >= left.right);
        }""")

    for i, (m, expected) in enumerate(zip(examples, EXPECTED)):
        if i:
            page.select_option("#sample", str(i))
        settle(page, m, expected[1])
        data = json.loads(download(page, "receipt"))
        assert data["model"] == m
        r = data["result"]
        check_export(m, r, *expected)
        labels = []
        for tab in page.locator(".tabs button").all():
            tab.tap() if mobile else tab.click()
            label = tab.inner_text()
            labels.append(label)
            assert page.locator(".tabs .active").inner_text() == label
            body = page.locator("#body")
            if label == "안전 정책":
                assert body.locator(".node").count() == len(r["policy"])
                assert body.locator(".flow b").all_text_contents() == [
                    s["action"] for row in r["policy"] for s in row["signals"]]
            elif label == "안전 규칙":
                assert body.locator(".flow").count() == len(m["rules"])
            else:
                assert body.locator(".node").count() == len(r["lower"]["nodes"])
                assert f"신호 {r['lower']['k']}종" in body.inner_text()
                if i == 5:
                    assert "시한 초과" in body.inner_text()
            check_layout()
            if (device, i, label) in [("desktop", 0, "안전 정책"), ("mobile", 5, "막히는 지점")]:
                screenshot(f"example-{i}")
        assert labels == ((["안전 정책"] if r["minK"] else []) +
                          (["더 줄일 수 없는 이유" if r["minK"] else "막히는 지점"] if r["lower"] else []) +
                          ["안전 규칙"])
        result["examples"].append({
            "index": i, "firstK": r["firstK"], "minK": r["minK"], "bits": r["bits"],
            "policy_rows": len(r["policy"]), "lower_ranks": [v["rank"] for v in
                r["lower"]["nodes"]] if r["lower"] else [], "tabs": labels,
        })

    # Exercise the file chooser, edit via input, export and re-import actual download.
    upload(page, "review.json", (root / "examples/0.json").read_bytes())
    settle(page, examples[0], 2)
    page.locator(".sensor input").nth(2).fill("버전 A")
    assert not page.locator("#receipt").is_visible() and not page.locator(".big").count()
    page.click("#run")
    modified = {**examples[1], "name": examples[0]["name"]}
    settle(page, modified, None)
    model_file = download(page, "save")
    assert json.loads(model_file) == modified
    before = json.loads(download(page, "receipt"))
    assert before["model"] == modified
    check_export(modified, before["result"], 1, None)
    page.select_option("#sample", "4")
    settle(page, examples[4], 3)
    upload(page, "rcc-model.json", model_file)
    settle(page, modified, None)
    assert json.loads(download(page, "receipt")) == before
    page.locator("#editor summary").click()
    page.locator("#raw").fill(json.dumps(examples[0], ensure_ascii=False))
    page.click("#sync")
    assert page.locator(".sensor input").nth(2).input_value() == "버전 B"
    page.click("#run")
    settle(page, examples[0], 2)
    page.locator("#editor summary").click()
    record("model_roundtrip_and_receipt", True, sensor_edit_bits=[1, None, 1])

    # Missing rule and size limit must withhold judgment, not certify impossibility.
    for name, content in [
        ("missing-rule", json.dumps({**examples[0], "rules": examples[0]["rules"][:-1]}).encode()),
        ("size", b" " * 2000001),
    ]:
        upload(page, name + ".json", content)
        page.wait_for_selector("#msg:not(:empty)")
        assert "판정 보류" in page.locator("#out").inner_text()
        assert not page.locator("#receipt").is_visible() and not page.locator(".big").count()
        record(name, True, message=page.locator("#msg").inner_text())

    # Feasible, not impossible: send the state (k=9), take its matching action.
    # 9+6 hits this engine's work cap; do not enumerate its maps in the UI test.
    ids = list("012345678")
    commands = list("uvwxyz")
    limited = {"name": "한도", "states": [{"id": x, "sensor": x, "safe": True} for x in ids],
               "commands": commands, "actions": ids, "initial": ids,
               "rules": [[x, c, a, [[x, "o", x == a]]]
                         for x in ids for c in commands for a in ids]}
    upload(page, "limit.json", json.dumps(limited).encode())
    page.wait_for_function("document.getElementById('msg').textContent.includes('계산 한도 초과')")
    assert "판정 보류" in page.locator("#out").inner_text()
    assert not page.locator("#receipt").is_visible() and not page.locator(".big").count()
    record("work_limit", True, message=page.locator("#msg").inner_text())

    # One state, one command, one enabled action: minimal stale-input case.
    smallest = {"name": "이전 모형", "commands": ["c"], "actions": ["a"], "initial": ["A"],
                "states": [{"id": "A", "sensor": "x", "safe": True}],
                "rules": [["A", "c", "a", [["A", "o", True]]]]}
    upload(page, "previous.json", json.dumps(smallest).encode())
    settle(page, smallest, 1)
    upload(page, "invalid.json", b"{")
    page.wait_for_selector("#msg:not(:empty)")
    assert not page.locator(".big").count()
    stale = page.locator(".sensor input").count()
    restored = None
    if stale:
        page.locator(".sensor input").first.fill("edit")
        page.click("#run")
        page.wait_for_selector(".big")
        restored = json.loads(download(page, "receipt"))["model"]["name"]
    record("malformed_stale_editor", stale == 0, stale_inputs=stale,
           hint=page.inner_text("#hint"), resurrected=restored)

    # Minimal control ambiguity: each state requires its own unique action.
    m = {"name": "두 센서", "initial": ["A", "B"], "commands": ["c"], "actions": ["a", "b"],
         "states": [{"id": "A", "sensor": "x", "safe": True},
                    {"id": "B", "sensor": "x\n", "safe": True}],
         "rules": [[state, "c", a, [[state, "o", state.lower() == a]]]
                   for state in "AB" for a in "ab"]}
    upload(page, "labels.json", json.dumps(m).encode())
    settle(page, m, 2)
    check_export(m, json.loads(download(page, "receipt"))["result"], 2, 2)
    values = page.locator(".sensor input").evaluate_all("fields => fields.map(e=>e.value)")
    policy_text = page.locator("#body .node").first.inner_text()
    record("ambiguous_sensor_view", len(set(values)) == 2 and "\\n" in policy_text,
           sensor_input_values=values, policy_text=policy_text)
    check_layout()
    if not mobile:
        screenshot("sensor")

    # Controlled latency injection, not a claim about normal disk performance.
    page.evaluate("""() => {
      const read = File.prototype.text;
      File.prototype.text = async function() {
        const bytes = await read.call(this);
        return new Promise((resolve,reject) => {
          window.releaseRead = () => resolve(bytes);
          window.rejectRead = () => reject(Error('synthetic read failure'));
        });
      };
    }""")
    upload(page, "slow.json", (root / "examples/2.json").read_bytes())
    page.wait_for_function("!!window.releaseRead")
    record("pending_stale_receipt", not page.locator("#receipt").is_visible(),
           visible_while_pending=page.locator("#receipt").is_visible())
    page.select_option("#sample", "1")
    settle(page, examples[1], None)
    page.evaluate("window.releaseRead()")
    page.wait_for_selector(".big")
    current = json.loads(download(page, "receipt"))["model"]["name"]
    record("late_file_overwrite", current == examples[1]["name"],
           latest_selection=examples[1]["name"], shown_model=current)

    page.evaluate("delete window.rejectRead")
    upload(page, "read-error.json", (root / "examples/2.json").read_bytes())
    page.wait_for_function("!!window.rejectRead")
    page.evaluate("window.rejectRead()")
    page.wait_for_function("""() => !!document.getElementById('msg').textContent ||
                                      !!document.querySelector('.big')""")
    record("read_failure_stale_result", not page.locator("#receipt").is_visible()
           and bool(page.locator("#msg").inner_text()),
           error=page.locator("#msg").inner_text(),
           visible_receipt=page.locator("#receipt").is_visible())
    ctx.close()
    result.update({"uncaught_page_errors": errors, "external_requests": external})
    assert not external
    return result


def main():
    if not __debug__:
        raise SystemExit("Assertions required; do not run with -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lab", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--baseline", action="store_true", help="Expect original UI failure set")
    args = parser.parse_args()
    root = args.lab.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    names = ["page", "examples.js", "engine.js", HTML, "ui_test.py"]
    names.extend(f"examples/{i}.json" for i in range(len(EXPECTED)))
    sources = {name: digest(root / name) for name in names}
    assert (root / HTML).read_text() == (root / "page").read_text().replace(
        "/*ENGINE*/", (root / "engine.js").read_text()).replace(
        "/*EXAMPLES*/", (root / "examples.js").read_text())
    examples = [json.loads((root / f"examples/{i}.json").read_text()) for i in range(len(EXPECTED))]
    report = {"mode": "original" if args.baseline else "regression",
              "script_sha256": digest(Path(__file__)), "sources_sha256": sources,
              "python": platform.python_version(), "playwright": version("playwright")}
    with sync_playwright() as p:
        browser = p.chromium.launch()
        report["chromium"] = browser.version
        report["runs"] = [run_browser(browser, root, args.out, *device, examples)
                          for device in [("desktop", 1240, 830), ("mobile", 390, 844)]]
        browser.close()
    (args.out / "run.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    for run in report["runs"]:
        print(run["device"], "failed probes:", run["failed"])
        assert set(run["failed"]) == (ORIGINAL_FAILURES if args.baseline else set())
        assert len(run["uncaught_page_errors"]) == (1 if args.baseline else 0)


if __name__ == "__main__":
    main()
