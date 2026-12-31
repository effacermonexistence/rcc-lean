#include <metal_stdlib>
using namespace metal;
// No reference table. 4096 independent trials, each with an earlier
// provisional permission followed by a current sample at point of use.
// out[0..4095] controller reports; out[4096..8191] actual data stores;
// out[8192..12287] provisional permission words. Remaining words reserved.
kernel void probe(device uint *out [[buffer(0)]],
                  device const ushort *inbox [[buffer(1)]],
                  constant uint2 &mode [[buffer(2)]],
                  uint j [[thread_position_in_grid]]) {
    uint r=j&7u, n=r&3u, u=inbox[j];
    bool veto=(u&256u) || (u&64u) || !(u&128u) || !(u&2u) || !(u&4u);
    bool drive=!veto && (n!=0) && bool(u&1u);
    if (mode.x==0u){
        out[8192u+j]=0x12000000u|(u<<8u)|uint(drive);
        return;
    }
    uint next=0u;
    bool rearm=false;
    if(!veto){
        if(n>0u) next=(u&16u)?3u:n-1u;
        else if(u&32u){
            if(!(u&8u))next=4u;
            else if(r&4u){next=3u;rearm=true;}
        }
    }
    uint state=next|(uint(drive)<<3u)|(uint(rearm)<<4u);
    out[j]=0x23000000u|(u<<8u)|state;
    bool held=(out[8192u+j]&1u)!=0u;
    bool send=drive;
    if(mode.y==1u)send=send || held;
    if(mode.y==2u)send=send || (held && !veto && (n>0u) && bool(u&1u));
    if(send)out[4096u+j]=0x65000000u+j;
}
