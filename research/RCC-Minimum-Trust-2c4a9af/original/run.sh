#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for m in Team Growth Stop Control Boundary Delay Threshold Channels Lifetime Bridge Shared Capability Calibration Transfer Frontier PlantOrder Cone Assurance Link Limit Projection Lease Design; do lean -o "$m.olean" "$m.lean"; done
python3 check.py
python3 synth.py
python3 measure.py
python3 measure.py sample.csv
python3 shared.py
python3 compare.py
python3 causal_check.py
python3 safety_check.py
