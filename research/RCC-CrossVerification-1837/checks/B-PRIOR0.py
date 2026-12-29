from fractions import Fraction as F
count = 0
for n in range(1,41):
    for t in range(n,121):
        m = 2*(t-n//2+1)
        L = m-t
        assert L == 1+m//2-n//2 and L > 0
        assert all(i-t <= 1+i//2-n//2 for i in range(t,m+1))
        assert 2**(L+n//2) == 2**(1+m//2)
        mass = sum(F(2**(i-t), 2**(8+i//2)) for i in range(t+1,m+1))
        assert mass <= 4*F(2, 2**(8+n//2))
        count += 1
assert count == 4020
for n in range(1,14):
    for j in range(n,n+15):
        m = 2**n//3+1
        assert m*2**(j-n)*3 > 2**j
        assert m*2**(j-n)*6 > 2**(j+1)
