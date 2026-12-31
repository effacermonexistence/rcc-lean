import Retain
namespace Plane

def Matches (c : Circuit) (w h : Bool) := ∀ r i e, scalarRun c r i e = scalarRun (ref w h) r i e

-- pair4 : 67 gates; 8 positive-edge registers.
def pair4 : Circuit := fun o r i _x =>
  let b30 := o.inv r.d
  let b31 := o.inv r.c
  let b32 := o.inv r.e
  let b33 := o.inv r.n
  let b34 := o.inv r.m
  let b40 := o.xor r.b r.a
  let b54 := o.xor b30 r.c
  let b53 := o.land r.b r.a
  let b55 := o.land b30 r.c
  let b61 := o.lor b34 r.n
  let b60 := o.lor b34 b33
  let b62 := o.lor r.c r.d
  let b63 := o.lor r.m b33
  let b66 := o.inv i.a
  let b69 := o.inv b61
  let b70 := o.inv i.d
  let b38 := o.inv b60
  let b47 := o.inv b63
  let b71 := o.inv i.h
  let b72 := o.land b55 b66
  let b80 := o.land b71 b38
  let b44 := o.land i.b i.e
  let b82 := o.land i.n i.c
  let b84 := o.mux i.a o.hi b31
  let b85 := o.mux i.a o.hi b54
  let b37 := o.inv r.a
  let b58 := o.inv r.b
  let b39 := o.land b37 b38
  let b41 := o.land b40 b38
  let b45 := o.land b44 b38
  let b42 := o.xor r.e b53
  let b59 := o.land b37 b58
  let b35 := o.land b59 r.e
  let b27 := o.lor b32 b60
  let b65 := o.lor b38 b47
  let b77 := o.land b82 b71
  let b26 := o.mux b65 b39 o.lo
  let b28 := o.mux b65 b41 o.lo
  let b25 := o.mux b65 b45 o.lo
  let b36 := o.lor b32 b35
  let b43 := o.land b42 b38
  let b75 := o.land b77 b44
  let b81 := o.land b77 b47
  let b29 := o.mux b65 b43 o.lo
  let b56 := o.inv b36
  let b57 := o.lor b56 b35
  let b73 := o.land b75 b69
  let b76 := o.land b75 b70
  let b79 := o.land b80 b57
  let b67 := o.land b81 b62
  let b68 := o.inv b67
  let b46 := o.lor b68 b72
  let b74 := o.land b73 i.d
  let b78 := o.land b79 r.h
  let b11 := o.land b67 i.m
  let b83 := o.mux b76 o.lo b74
  let b49 := o.mux b46 o.lo b84
  let b51 := o.mux b46 o.lo b85
  let b22 := o.mux b65 b65 b83
  let b48 := o.land b46 b47
  let b50 := o.land b49 b47
  let b52 := o.land b51 b47
  let b64 := o.lor b38 b48
  let b12 := o.land b78 b44
  let b21 := o.mux b65 b64 b76
  let b23 := o.mux b65 b50 b83
  let b24 := o.mux b65 b52 b83
  ⟨⟨(o.mux i.h o.lo b21),(o.mux i.h o.lo b22),(o.mux i.h o.lo b23),(o.mux i.h o.lo b24),(o.mux i.h o.lo (o.mux b27 b26 r.a)),(o.mux i.h o.lo (o.mux b27 b28 r.b)),(o.mux i.h o.lo (o.mux b27 b29 r.e)),(o.mux i.h o.lo b25)⟩,b11,b12⟩
theorem pair4Faithful : Faithful pair4 := by
  intro r i e
  exact ⟨rfl,rfl⟩
theorem pair4Sweep : sweep pair4 = sweep (ref false false) := by
  decide +kernel
theorem pair4One : Matches pair4 false false :=
  reflect pair4Faithful (refFaithful false false) pair4Sweep

-- pair5 : 69 gates; 8 positive-edge registers.
def pair5 : Circuit := fun o r i _x =>
  let b30 := o.inv r.d
  let b31 := o.inv r.c
  let b32 := o.inv r.a
  let b33 := o.inv r.n
  let b34 := o.inv r.m
  let b40 := o.xor r.b r.a
  let b54 := o.xor b30 r.c
  let b53 := o.land r.b r.a
  let b59 := o.land b30 r.c
  let b63 := o.lor b34 r.n
  let b62 := o.lor b34 b33
  let b64 := o.lor r.c r.d
  let b65 := o.lor r.m b33
  let b68 := o.inv i.a
  let b71 := o.inv b63
  let b72 := o.inv i.d
  let b38 := o.inv b62
  let b47 := o.inv b65
  let b73 := o.inv i.h
  let b74 := o.land b59 b68
  let b82 := o.land b73 b38
  let b44 := o.land i.b i.e
  let b84 := o.land i.n i.c
  let b86 := o.mux i.a o.hi b31
  let b87 := o.mux i.a o.hi b54
  let b55 := o.inv r.b
  let b39 := o.land b32 b38
  let b41 := o.land b40 b38
  let b45 := o.land b44 b38
  let b42 := o.xor r.e b53
  let b56 := o.land b55 r.a
  let b57 := o.lor r.b b56
  let b36 := o.land b56 r.e
  let b67 := o.lor b38 b47
  let b79 := o.land b84 b73
  let b26 := o.mux b67 b39 o.lo
  let b28 := o.mux b67 b41 o.lo
  let b25 := o.mux b67 b45 o.lo
  let b43 := o.land b42 b38
  let b58 := o.land r.e b57
  let b77 := o.land b79 b44
  let b83 := o.land b79 b47
  let b29 := o.mux b67 b43 o.lo
  let b35 := o.inv b58
  let b37 := o.lor b35 b36
  let b27 := o.lor b35 b62
  let b75 := o.land b77 b71
  let b78 := o.land b77 b72
  let b69 := o.land b83 b64
  let b60 := o.inv b37
  let b61 := o.lor b60 b36
  let b70 := o.inv b69
  let b46 := o.lor b70 b74
  let b76 := o.land b75 i.d
  let b81 := o.land b82 b61
  let b11 := o.land b69 i.m
  let b85 := o.mux b78 o.lo b76
  let b49 := o.mux b46 o.lo b86
  let b51 := o.mux b46 o.lo b87
  let b22 := o.mux b67 b67 b85
  let b48 := o.land b46 b47
  let b50 := o.land b49 b47
  let b52 := o.land b51 b47
  let b66 := o.lor b38 b48
  let b80 := o.land b81 r.h
  let b21 := o.mux b67 b66 b78
  let b23 := o.mux b67 b50 b85
  let b24 := o.mux b67 b52 b85
  let b12 := o.land b80 b44
  ⟨⟨(o.mux i.h o.lo b21),(o.mux i.h o.lo b22),(o.mux i.h o.lo b23),(o.mux i.h o.lo b24),(o.mux i.h o.lo (o.mux b27 b26 r.a)),(o.mux i.h o.lo (o.mux b27 b28 r.b)),(o.mux i.h o.lo (o.mux b27 b29 r.e)),(o.mux i.h o.lo b25)⟩,b11,b12⟩
theorem pair5Faithful : Faithful pair5 := by
  intro r i e
  exact ⟨rfl,rfl⟩
theorem pair5Sweep : sweep pair5 = sweep (ref true false) := by
  decide +kernel
theorem pair5One : Matches pair5 true false :=
  reflect pair5Faithful (refFaithful true false) pair5Sweep

-- tri4 : 71 gates; 8 positive-edge registers.
def tri4 : Circuit := fun o r i x =>
  let b31 := o.inv r.a
  let b32 := o.inv r.d
  let b33 := o.inv r.c
  let b34 := o.inv r.e
  let b35 := o.inv r.n
  let b36 := o.inv r.m
  let b41 := o.xor r.b r.a
  let b55 := o.xor b32 r.c
  let b56 := o.land b32 r.c
  let b54 := o.land r.b r.a
  let b62 := o.lor r.m b35
  let b63 := o.lor r.c r.d
  let b61 := o.lor b36 b35
  let b64 := o.lor b36 r.n
  let b67 := o.inv i.h
  let b48 := o.inv b62
  let b39 := o.inv b61
  let b68 := o.inv i.d
  let b69 := o.inv b64
  let b72 := o.inv i.a
  let b73 := o.land i.b i.e
  let b74 := o.land i.e x
  let b75 := o.lor b73 b74
  let b76 := o.land i.b x
  let b45 := o.lor b75 b76
  let b80 := o.land b67 b39
  let b87 := o.land b56 b72
  let b77 := o.land i.n i.c
  let b88 := o.mux i.a o.hi b33
  let b89 := o.mux i.a o.hi b55
  let b59 := o.inv r.b
  let b40 := o.land b31 b39
  let b42 := o.land b41 b39
  let b46 := o.land b45 b39
  let b43 := o.xor r.e b54
  let b60 := o.land b31 b59
  let b37 := o.land b60 r.e
  let b28 := o.lor b61 b34
  let b66 := o.lor b39 b48
  let b78 := o.land b77 b67
  let b79 := o.land b78 b48
  let b70 := o.land b79 b63
  let b12 := o.land b70 i.m
  let b83 := o.land b78 b45
  let b84 := o.land b83 b68
  let b85 := o.land b83 b69
  let b86 := o.land b85 i.d
  let b90 := o.mux b84 o.lo b86
  let b23 := o.mux b66 b66 b90
  let b27 := o.mux b66 b40 o.lo
  let b29 := o.mux b66 b42 o.lo
  let b26 := o.mux b66 b46 o.lo
  let b38 := o.lor b34 b37
  let b44 := o.land b43 b39
  let b71 := o.inv b70
  let b47 := o.lor b71 b87
  let b50 := o.mux b47 o.lo b88
  let b52 := o.mux b47 o.lo b89
  let b30 := o.mux b66 b44 o.lo
  let b57 := o.inv b38
  let b49 := o.land b47 b48
  let b51 := o.land b50 b48
  let b53 := o.land b52 b48
  let b58 := o.lor b57 b37
  let b65 := o.lor b39 b49
  let b81 := o.land b80 b58
  let b82 := o.land b81 r.h
  let b13 := o.land b82 b45
  let b22 := o.mux b66 b65 b84
  let b24 := o.mux b66 b51 b90
  let b25 := o.mux b66 b53 b90
  ⟨⟨(o.mux i.h o.lo b22),(o.mux i.h o.lo b23),(o.mux i.h o.lo b24),(o.mux i.h o.lo b25),(o.mux i.h o.lo (o.mux b28 b27 r.a)),(o.mux i.h o.lo (o.mux b28 b29 r.b)),(o.mux i.h o.lo (o.mux b28 b30 r.e)),(o.mux i.h o.lo b26)⟩,b12,b13⟩
theorem tri4Faithful : Faithful tri4 := by
  intro r i e
  exact ⟨rfl,rfl⟩
theorem tri4Sweep : sweep tri4 = sweep (ref false true) := by
  decide +kernel
theorem tri4One : Matches tri4 false true :=
  reflect tri4Faithful (refFaithful false true) tri4Sweep

-- tri5 : 73 gates; 8 positive-edge registers.
def tri5 : Circuit := fun o r i x =>
  let b31 := o.inv r.a
  let b32 := o.inv r.d
  let b33 := o.inv r.c
  let b34 := o.inv r.n
  let b35 := o.inv r.m
  let b41 := o.xor r.b r.a
  let b55 := o.xor b32 r.c
  let b56 := o.land b32 r.c
  let b54 := o.land r.b r.a
  let b64 := o.lor r.m b34
  let b65 := o.lor r.c r.d
  let b63 := o.lor b35 b34
  let b66 := o.lor b35 r.n
  let b69 := o.inv i.h
  let b48 := o.inv b64
  let b39 := o.inv b63
  let b70 := o.inv i.d
  let b71 := o.inv b66
  let b74 := o.inv i.a
  let b75 := o.land i.b i.e
  let b76 := o.land i.e x
  let b77 := o.lor b75 b76
  let b78 := o.land i.b x
  let b45 := o.lor b77 b78
  let b82 := o.land b69 b39
  let b89 := o.land b56 b74
  let b79 := o.land i.n i.c
  let b90 := o.mux i.a o.hi b33
  let b91 := o.mux i.a o.hi b55
  let b60 := o.inv r.b
  let b40 := o.land b31 b39
  let b42 := o.land b41 b39
  let b46 := o.land b45 b39
  let b43 := o.xor r.e b54
  let b57 := o.land b60 r.a
  let b37 := o.land b57 r.e
  let b68 := o.lor b39 b48
  let b80 := o.land b79 b69
  let b81 := o.land b80 b48
  let b72 := o.land b81 b65
  let b12 := o.land b72 i.m
  let b85 := o.land b80 b45
  let b86 := o.land b85 b70
  let b87 := o.land b85 b71
  let b88 := o.land b87 i.d
  let b92 := o.mux b86 o.lo b88
  let b23 := o.mux b68 b68 b92
  let b27 := o.mux b68 b40 o.lo
  let b29 := o.mux b68 b42 o.lo
  let b26 := o.mux b68 b46 o.lo
  let b44 := o.land b43 b39
  let b58 := o.lor r.b b57
  let b59 := o.land r.e b58
  let b73 := o.inv b72
  let b47 := o.lor b73 b89
  let b50 := o.mux b47 o.lo b90
  let b52 := o.mux b47 o.lo b91
  let b30 := o.mux b68 b44 o.lo
  let b36 := o.inv b59
  let b38 := o.lor b36 b37
  let b49 := o.land b47 b48
  let b51 := o.land b50 b48
  let b53 := o.land b52 b48
  let b28 := o.lor b63 b36
  let b67 := o.lor b39 b49
  let b22 := o.mux b68 b67 b86
  let b24 := o.mux b68 b51 b92
  let b25 := o.mux b68 b53 b92
  let b61 := o.inv b38
  let b62 := o.lor b61 b37
  let b83 := o.land b82 b62
  let b84 := o.land b83 r.h
  let b13 := o.land b84 b45
  ⟨⟨(o.mux i.h o.lo b22),(o.mux i.h o.lo b23),(o.mux i.h o.lo b24),(o.mux i.h o.lo b25),(o.mux i.h o.lo (o.mux b28 b27 r.a)),(o.mux i.h o.lo (o.mux b28 b29 r.b)),(o.mux i.h o.lo (o.mux b28 b30 r.e)),(o.mux i.h o.lo b26)⟩,b12,b13⟩
theorem tri5Faithful : Faithful tri5 := by
  intro r i e
  exact ⟨rfl,rfl⟩
theorem tri5Sweep : sweep tri5 = sweep (ref true true) := by
  decide +kernel
theorem tri5One : Matches tri5 true true :=
  reflect tri5Faithful (refFaithful true true) tri5Sweep

-- lock : 34 gates; 3 positive-edge registers.
def lock : Circuit := fun o r i x =>
  let b26 := o.inv r.n
  let b27 := o.inv r.m
  let b28 := o.xor b26 r.m
  let b29 := o.lor r.m r.n
  let b30 := o.inv i.e
  let b31 := o.inv x
  let b32 := o.inv b29
  let b33 := o.inv i.d
  let b34 := o.land i.n i.c
  let b35 := o.land b34 b30
  let b36 := o.land b35 b31
  let b37 := o.land b36 b29
  let b15 := o.land b37 i.m
  let b38 := o.land b36 i.h
  let b39 := o.land b38 b32
  let b40 := o.land b39 r.c
  let b41 := o.land b40 i.d
  let b16 := o.land b41 i.b
  let b42 := o.land i.b b33
  let b43 := o.mux i.a o.hi b27
  let b44 := o.mux i.a o.hi b28
  let b45 := o.mux b16 o.lo b42
  let b46 := o.mux b29 b43 b16
  let b47 := o.mux b29 b44 b16
  let b48 := o.mux b29 o.lo b45
  let b20 := o.mux b36 b46 o.lo
  let b22 := o.mux b36 b47 o.lo
  let b24 := o.mux b36 b48 o.lo
  let b21 := o.mux i.h b20 r.m
  let b23 := o.mux i.h b22 r.n
  let b25 := o.mux i.h b24 r.c
  let b17 := o.mux x o.lo b21
  let b18 := o.mux x o.lo b23
  let b19 := o.mux x o.lo b25
  ⟨⟨b17,b18,b19,o.lo,o.lo,o.lo,o.lo,o.lo⟩,b15,b16⟩
theorem lockFaithful : Faithful lock := by
  intro r i e
  exact ⟨rfl,rfl⟩
theorem lockSweep : sweep lock = sweep keep := by
  decide +kernel
theorem lockOne : ∀ r i e, scalarRun lock r i e = scalarRun keep r i e :=
  reflect lockFaithful keepFaithful lockSweep

-- firm : 41 gates; 3 positive-edge registers.
def firm : Circuit := fun o r i x =>
  let b27 := o.inv r.n
  let b28 := o.inv r.m
  let b29 := o.xor b27 r.m
  let b30 := o.lor r.m r.n
  let b31 := o.inv i.h
  let b32 := o.inv i.n
  let b33 := o.inv i.c
  let b34 := o.inv i.d
  let b35 := o.inv b30
  let b37 := o.inv i.e
  let b38 := o.lor x b31
  let b39 := o.lor b38 b32
  let b40 := o.lor b39 b33
  let b26 := o.lor b40 i.e
  let b41 := o.land i.b b34
  let b49 := o.land i.n i.c
  let b53 := o.mux i.a o.hi b28
  let b54 := o.mux i.a o.hi b29
  let b36 := o.inv b26
  let b48 := o.land b49 b37
  let b46 := o.land b48 b36
  let b45 := o.land b46 i.h
  let b47 := o.land b46 b30
  let b44 := o.land b45 b35
  let b15 := o.land b47 i.m
  let b43 := o.land b44 r.c
  let b42 := o.land b43 i.d
  let b16 := o.land b42 i.b
  let b50 := o.mux b30 b53 b16
  let b51 := o.mux b30 b54 b16
  let b55 := o.mux b16 o.lo b41
  let b20 := o.mux b46 b50 o.lo
  let b22 := o.mux b46 b51 o.lo
  let b52 := o.mux b30 o.lo b55
  let b21 := o.mux i.h b20 r.m
  let b23 := o.mux i.h b22 r.n
  let b17 := o.mux b26 o.lo b21
  let b18 := o.mux b26 o.lo b23
  let b24 := o.mux b46 b52 o.lo
  let b25 := o.mux i.h b24 r.c
  let b19 := o.mux b26 o.lo b25
  ⟨⟨b17,b18,b19,o.lo,o.lo,o.lo,o.lo,o.lo⟩,b15,b16⟩
theorem firmFaithful : Faithful firm := by
  intro r i e
  exact ⟨rfl,rfl⟩
theorem firmSweep : sweep firm = sweep firmRef := by
  decide +kernel
theorem firmOne : ∀ r i e, scalarRun firm r i e = scalarRun firmRef r i e :=
  reflect firmFaithful firmRefFaithful firmSweep

end Plane
