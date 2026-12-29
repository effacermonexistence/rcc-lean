from playwright.sync_api import sync_playwright
from pathlib import Path
with sync_playwright() as p:
 b=p.chromium.launch(args=['--no-sandbox'])
 page=b.new_page()
 page.on("pageerror",lambda e:print(e))
 page.goto(Path('RCC-Control-Lab.html').resolve().as_uri())
 for w in [390,1240]:
  page.set_viewport_size(dict(width=w,height=830))
  for i,val in enumerate(['1','불가능','0','1','2','불가능']):
   page.select_option('#sample',str(i))
   page.wait_for_selector('.big',timeout=2600)
   assert page.inner_text('.big')==val
   assert page.evaluate('document.documentElement.scrollWidth<=innerWidth')
   for button in page.locator('.tabs button').all():button.click()
  print('PASS',w)
 page.select_option('#sample','0')
 page.locator('.sensor input').nth(2).fill('버전 A')
 page.click('#run')
 page.wait_for_selector('.big')
 assert page.inner_text('.big')=='불가능'
 page.set_input_files('#file','examples/4.json')
 page.wait_for_function("document.querySelector('.big')?.textContent==='2'")
 with page.expect_download() as d:page.click('#receipt')
 assert d.value.suggested_filename=='rcc-result.json'
 print('PASS edit/import/export')
 b.close()
