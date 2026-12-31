"""Create a portable, inspectable offline receiver. No credentials, model calls, installers or server."""
from pathlib import Path
import zipfile,json,secrets,sys
from interlock import hw,canon,sha,check
root=Path(__file__).resolve().parent
def pack(out,request,air):
    with zipfile.ZipFile(out,'x') as z:
        for k,v in [('__main__.py',(root/'station.py').read_bytes()),
                    ('interlock.py',(root/'interlock.py').read_bytes()),
                    ('stimuli.py',(root/'stimuli.py').read_bytes()),
                    ('request.json',canon(request)),('air.json',air)]:
            info=zipfile.ZipInfo(k);info.external_attr=0o600<<16
            z.writestr(info,v)
if __name__=='__main__':
    b=(root/'evidence/air.json').read_bytes()
    request=dict(trial='RCC-Two-Host-v1',air_sha256=sha(b),source=hw(),run_id=secrets.token_hex(16))
    dest=root/'RCC-Pro-Trial.pyz'
    pack(dest,request,b)
    print(request['source'],request['run_id'],sha(dest.read_bytes()))
