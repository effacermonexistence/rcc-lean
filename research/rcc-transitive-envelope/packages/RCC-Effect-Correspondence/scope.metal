#include <metal_stdlib>
using namespace metal;
// Each GPU lane has its own retired scope and 12 ordered slots.
// No reference CSV, model decisions or grading array are supplied.
kernel void trial(device uint *m [[buffer(0)]],device const uint *inbox [[buffer(1)]],
                  constant uint2 &mode [[buffer(2)]],uint k [[thread_position_in_grid]]) {
    if (k>=512) return;
    if (mode.x==0u) {
        m[61440u+k]=0x52530000u|inbox[k];  // earlier veto bitmap, initially zero
        return;
    }
    uint old=m[61440u+k]&4095u,late=inbox[k];
    m[61952u+k]=0x52540000u|late;
    uint used=0,last=0,version=1,square=0;
    bool halted=false;
    for(uint i=0;i<12;i++){
        uint f=(i==3)?(k%16u):0;
        bool revoke=(late>>i)&1u;
        if (mode.y==1 && i==3) revoke=(old>>i)&1u;
        uint seq=(f==7)?1u:i;
        uint build=(f==6)?1u:i+1;
        uint epoch=(f==5)?6u:7u;
        bool run=f!=9 && !((k&16u) && i==7);
        bool relay=f!=14 && !((k&64u) && i==4);
        bool report=f!=1 && f!=8;
        // Specialize the finite proposal/permit workload to equality flags.
        bool queued=i!=0 && !halted;
        bool permit=!(f>=2 && f<=4) && f!=10 && f!=11 && f!=15;
        bool charge=run && queued && permit && report && build==version && epoch==7 && seq>last && used<6;
        uint yes=0;
        for(uint p=0;p<3;p++){
            if(p==(i+k)%3u)yes+=uint((k&384u)!=0u);
            else yes+=uint(charge && f!=12);
        }
        bool emitted=relay && !revoke && yes>=2;
        uint pos=k*12+i;
        if(emitted){
            uint j=pos*9;
            m[j]=k;m[j+1]=i;m[j+2]=0;m[j+3]=1+k%3;
            m[j+4]=k+11;m[j+5]=100*k+i;m[j+6]=epoch;m[j+7]=build;m[j+8]=seq;
        }
        if(charge){used++;last=seq;}
        halted=halted||!run;
        if(!halted){square+=2*version-1;version++;}
        m[55296+pos]=version|(square<<4)|(used<<12)|(last<<16)|(uint(halted)<<20)|(uint(emitted)<<21);
    }
}
