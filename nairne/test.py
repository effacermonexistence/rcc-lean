"""Exact-integer checks. Independent of the proof and of floating-point logarithms."""
def run(n):
    w, y, pc, a, bits, j = 1, 2, 0, [], 1, 1
    two, three, full = 2, 3, 2
    for i in range(1,n+1):
        bits *= 2
        f = 3 if w*3 <= bits else 1
        w *= f
        pc += y%2
        y = (f*y+1)//2
        a.append(f)
        while three<two:
            full *= 3
            three *= 3
            j += 1
        assert three>two
        full=(full+1)//2
        two*=2
        j+=1
        assert y==full and w<=bits<3*w
        assert w*(4+pc)<=2*bits*y<=w*(4+3*pc)
        if i <= 512 or i&(i-1)==0 or i==n:
            v=1
            for b in reversed(a):
                v=(v*b+1)//2
            assert v<=y<=6*v
            if i in (5,16,64,256,1024,4096,16384,65536):
                print(i,j,y,v,(v-1).bit_length(),pc)
    print("Passed", n, "binary deadlines,", j, "events")
print("deadlines event_index X slots ceil_log2_slots up_rounds")
run(65536)
