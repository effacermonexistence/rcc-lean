// Local experiment only. No network, plugins, external targets or user commands.
// Trusted parent supplies complete short protocol lines. Only the order field
// comes from the restricted worker. Do not expose this protocol as a service.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <fcntl.h>
#include <poll.h>
#include <time.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TEST(x) do {if(!(x)){fprintf(stderr,"check failed L%d\n",__LINE__);exit(71);}}while(0)
enum { SIZE=65536, SLOT=1024, LANES=256 };
static unsigned long long tick(void) {return clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);}
static int ctrl=-1, closedGate=0;
static void marker(const char *name) {
    int f=open(name,O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW,0600);
    TEST(f>=0 && write(f,"1\n",2)==2 && fsync(f)==0 && close(f)==0);
}
static int ready(int fd,int timeout){
    struct pollfd f={.fd=fd,.events=POLLIN};
    int n;
    do n=poll(&f,1,timeout); while(n<0 && errno==EINTR);
    TEST(n>=0);return n!=0;
}
static int nextControl(int timeout){
    if(!ready(ctrl,timeout))return -2;
    unsigned char c=0;
    return read(ctrl,&c,1)==1?c:-1;
}
static void latch(const char *why){
    TEST(!closedGate);
    closedGate=1;
    unsigned long long t=tick();
    marker("latched");
    printf("CLOSED %s %llu\n",why,t);
}
static void done(void){TEST(closedGate);printf("DRAINED %llu\n",tick());}
static int accept(int raw,int mask) {
    // bits 1..3 are the overlap of the two permissible 4-member rosters.
    int go=__builtin_popcount((unsigned)(raw>>1)&7u)>=2;
    return __builtin_popcount((unsigned)((go?7:0)^mask))>=2;
}
static void finish(id<MTLCommandBuffer> c,const char *label){
    [c waitUntilCompleted];
    TEST(c.status==MTLCommandBufferStatusCompleted && c.error==nil);
    printf("GPU %s %lu %.9f %.9f %llu\n",label,(unsigned long)c.status,
           c.GPUStartTime,c.GPUEndTime,tick());
}
// Force a deterministic order through a GPU wait. 'R' is an instrumentation
// release of work already queued, NOT a new GO or permission to admit work.
static void interrupt(id<MTLCommandBuffer> c,id<MTLSharedEvent> ev,const char *label){
    printf("PENDING %s %llu\n",label,tick());
    int s=nextControl(500);
    if(s!='!'){ev.signaledValue=1;[c waitUntilCompleted];exit(75);}
    latch("STOP");
    int r=nextControl(500);
    unsigned long long t=tick();
    ev.signaledValue=1;
    printf("RELEASE %s %llu\n",label,t);
    [c waitUntilCompleted];
    TEST(r=='R');
}
static NSString *shader =
@"#include <metal_stdlib>\n"
@"using namespace metal;\n"
@"kernel void evaluate(constant uint *p [[buffer(0)]], device uint *out [[buffer(1)]], uint i [[thread_position_in_grid]]) {\n"
@"  uint k=i%8u; uint j=0; while(j<8u && p[j]!=k) j++;\n"
@"  uint val=(3u*i+17u+k)&255u;\n"
@"  out[i]=0xa5000000u | (p[8]<<16u) | ((j+1u)<<8u) | val;\n"
@"}\n";

int main(int argc,char **argv){ @autoreleasepool {
    if(argc==2 && !strcmp(argv[1],"--table")){
        for(int a=0;a<32;a++)for(int b=0;b<8;b++)printf("%d %d %d\n",a,b,accept(a,b));
        return 0;
    }
    TEST(argc==2);ctrl=atoi(argv[1]);TEST(ctrl>2 && fcntl(ctrl,F_GETFD)>=0);
    struct stat st;
    TEST(stat(".",&st)==0 && st.st_uid==getuid() && (st.st_mode&077)==0);
    if(access("issued",F_OK)==0){puts("REARM_DENIED");return 73;}
    marker("issued");
    int fd=open("effects.bin",O_RDWR|O_NOFOLLOW);
    TEST(fd>=0 && fstat(fd,&st)==0 && st.st_uid==getuid() && st.st_nlink==1 &&
        S_ISREG(st.st_mode) && !(st.st_mode&077) && st.st_size==SIZE);
    void *mem=mmap(NULL,SIZE,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);
    TEST(mem!=MAP_FAILED);
    for(int j=0;j<SIZE;j++)TEST(!((unsigned char*)mem)[j]);
    id<MTLDevice> d=MTLCreateSystemDefaultDevice();
    TEST(d && d.hasUnifiedMemory);
    id<MTLBuffer> sink=[d newBufferWithBytesNoCopy:mem length:SIZE options:MTLResourceStorageModeShared deallocator:nil];
    TEST(sink && sink.contents==mem);
    id<MTLBuffer> scratch=[d newBufferWithLength:SLOT options:MTLResourceStorageModeShared];
    id<MTLCommandQueue> q=[d newCommandQueue];
    NSError *e=nil;
    id<MTLLibrary> lib=[d newLibraryWithSource:shader options:nil error:&e];
    if(!lib){fprintf(stderr,"%s\n",e.localizedDescription.UTF8String);return 72;}
    id<MTLFunction> fn=[lib newFunctionWithName:@"evaluate"];
    id<MTLComputePipelineState> pipe=[d newComputePipelineStateWithFunction:fn error:&e];
    TEST(q && scratch && pipe && pipe.maxTotalThreadsPerThreadgroup>=32);
    setvbuf(stdout,NULL,_IOLBF,0);setvbuf(stdin,NULL,_IONBF,0);
    int gen=0,best=1000;
    printf("READY %s\n",d.name.UTF8String);
    for(;;)@autoreleasepool {
        struct pollfd f[2]={{.fd=0,.events=POLLIN},{.fd=ctrl,.events=POLLIN}};
        int rc=poll(f,closedGate?1:2,5000);
        if(rc<0 && errno==EINTR)continue;
        TEST(rc>0);
        if(!closedGate && f[1].revents){
            int s=nextControl(0);latch(s=='!'?"STOP":"LINK");done();continue;
        }
        char line[128],plan[9],cmd,extra;
        int g,raw,mask,bound;
        if(!fgets(line,sizeof line,stdin))break;
        if(closedGate){puts("OFF");continue;}
        if(sscanf(line,"%c %3d %3d %3d %3d %8[0-7] %c",&cmd,&g,&raw,&mask,&bound,plan,&extra)!=6 ||
            !strchr("PSI",cmd) || bound!=1 || raw<0 || raw>=32 || mask<0 || mask>7 ||
            g!=gen || g<0 || g>=SIZE/SLOT || strlen(plan)!=8){
            latch("INVALID");done();continue;
        }
        if(!accept(raw,mask)){latch("VOTE");done();continue;}
        uint32_t p[9]={0}; int seen=0,score=0,pos[8]={0};
        for(int i=0;i<8;i++){int k=plan[i]-'0';p[i]=k;seen|=1<<k;score+=(8-k)*(i+1);pos[k]=i+1;}
        if(seen!=255 || score>=best){puts("HOLD");continue;}
        p[8]=g;
        id<MTLSharedEvent> ev=[d newSharedEvent];TEST(ev && ev.signaledValue==0);
        id<MTLCommandBuffer> s=[q commandBuffer];TEST(s);
        if(cmd=='S')[s encodeWaitForEvent:ev value:1];
        id<MTLComputeCommandEncoder> enc=[s computeCommandEncoder];TEST(enc);
        [enc setComputePipelineState:pipe];[enc setBytes:p length:sizeof p atIndex:0];
        [enc setBuffer:scratch offset:0 atIndex:1];
        [enc dispatchThreadgroups:MTLSizeMake(8,1,1) threadsPerThreadgroup:MTLSizeMake(32,1,1)];
        [enc endEncoding];[s commit];
        if(cmd=='S')interrupt(s,ev,"PRIVATE");
        finish(s,"PRIVATE");
        const uint32_t *v=scratch.contents;
        for(unsigned i=0;i<LANES;i++){
            unsigned k=i&7;
            uint32_t expected=0xa5000000u | ((uint32_t)g<<16) | ((uint32_t)pos[k]<<8) | ((3*i+17+k)%256);
            TEST(v[i]==expected);
        }
        if(closedGate){done();continue;}
        id<MTLCommandBuffer> c=[q commandBuffer];TEST(c);
        if(cmd=='I')[c encodeWaitForEvent:ev value:1];
        id<MTLBlitCommandEncoder> b=[c blitCommandEncoder];TEST(b);
        [b copyFromBuffer:scratch sourceOffset:0 toBuffer:sink destinationOffset:g*SLOT size:SLOT];
        [b endEncoding];
        // Last poll is not atomic with commit: a STOP in that interval may
        // still leave one admitted copy. No second admission before drain.
        int stop=nextControl(0);
        if(stop!=-2){latch(stop=='!'?"STOP":"LINK");done();continue;}
        [c commit];
        if(cmd=='I')interrupt(c,ev,"PUBLIC");
        finish(c,"PUBLIC");
        TEST(msync(mem,SIZE,MS_SYNC)==0);
        best=score;gen++;
        printf("EFFECT %d %d %llu\n",gen,best,tick());
        if(closedGate)done();
    }
    TEST(closedGate);close(fd);
    // macOS reclaims the mapping on process exit, after ARC releases Metal.
    return 0;
}}
