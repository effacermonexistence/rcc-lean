from gpu import measured,names
def render(root):
    text='import WitnessWindow\nnamespace DeviceCapture\nopen Plane\n'
    for name in names:
        b=measured(root,name)
        x=[hex(sum(((v>>k)&1)<<i for i,v in enumerate(b))) for k in range(5)]
        text+=f'def {name} : Out Nat := ⟨⟨{x[0]},{x[1]},{x[2]},0,0,0,0,0⟩,{x[3]},{x[4]}⟩\n'
    return text+'end DeviceCapture\n'
if __name__=='__main__':
    from pathlib import Path
    import sys
    print(render(Path(sys.argv[1])),end='')
