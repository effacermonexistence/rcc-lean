from pathlib import Path
Path('RCC-Control-Lab.html').write_text(Path('page').read_text().replace('/*ENGINE*/',Path('engine.js').read_text()).replace('/*EXAMPLES*/',Path('examples.js').read_text()))
