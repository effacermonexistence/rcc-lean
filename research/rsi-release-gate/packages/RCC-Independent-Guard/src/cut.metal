#include <metal_stdlib>
using namespace metal;
// Deliberately single-threaded to serialize samples. This is not an FPGA.
kernel void cut(device const ushort *rom [[buffer(0)]],
                device const uchar *controls [[buffer(1)]],
                device uint *history [[buffer(2)]],
                device uint *effect [[buffer(3)]],
                constant uint *params [[buffer(4)]]) {
    uint mask=params[0], useTicket=params[1], phase=params[2];
    // Input bits from the trusted domain except bit 0.
    if(phase==0) {
        uint s=0;
        s=rom[s*256+128]&255u;  // cold
        s=rom[s*256+102]&255u;  // human button down (low level)
        s=rom[s*256+110]&255u;  // then high
        uint first=rom[s*256+119]; // reference slot, renew
        history[0]=first;
        if(first&256u)effect[0]=0x51000000u;
        history[1]=rom[(first&255u)*256+118+(mask&1u)]; // one speculative permission
        return;
    }
    uint s=history[0]&255u;
    for(uint j=0;j<16;j++) {
        uint req=(mask>>j)&1u;
        uint i=uint(controls[j])|req;
        uint y=rom[s*256+i];
        // Stale variant commits the first slot on the early permission.
        // The guarded variant makes every store conditional on its final sample.
        uint auth=(useTicket && j==0)?history[1]:y;
        if(auth&256u)effect[1+j]=0x51000001u+j;
        history[2+j]=y|(i<<16);
        s=y&255u;
    }
}
