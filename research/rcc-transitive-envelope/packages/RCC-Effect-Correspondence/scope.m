// Two submissions to an isolated scratch mapping. No physical actuator.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <sys/stat.h>
#include <sys/mman.h>
#include <poll.h>
#include <unistd.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define OK(x) do{if(!(x)){fprintf(stderr,"check failed: %d\n",__LINE__);exit(70);}}while(0)
enum { LEN=262144, IN=2048 };
static void encode(id<MTLCommandBuffer> cmd, id<MTLComputePipelineState> ps, id<MTLBuffer> dst,id<MTLBuffer> u, unsigned stage, unsigned mode){
    uint32_t v[]={stage,mode};
    id<MTLComputeCommandEncoder>x=[cmd computeCommandEncoder];OK(x);
    [x setComputePipelineState:ps]; [x setBuffer:dst offset:0 atIndex:0];
    [x setBuffer:u offset:0 atIndex:1]; [x setBytes:v length:sizeof v atIndex:2];
    [x dispatchThreadgroups:MTLSizeMake(16,1,1) threadsPerThreadgroup:MTLSizeMake(32,1,1)];
    [x endEncoding];
}
static void done(id<MTLCommandBuffer> b){
    [b waitUntilCompleted];OK(b.status==MTLCommandBufferStatusCompleted && b.error==nil);
    printf("GPU %lu %.9f %.9f\n",(unsigned long)b.status,b.GPUStartTime,b.GPUEndTime);
}
int main(int argc,char**argv){ @autoreleasepool{
    OK(argc==3);int mode=atoi(argv[2]);OK(mode>=0&&mode<=1);
    struct stat st;OK(!stat(".",&st)&&st.st_uid==getuid()&&!(st.st_mode&077));
    setvbuf(stdout,NULL,_IOLBF,0);
    int fd=open("out.bin",O_RDWR|O_EXCL|O_CREAT|O_NOFOLLOW,0600);
    OK(fd>=0&&ftruncate(fd,LEN)==0);
    void*m=mmap(NULL,LEN,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);OK(m!=MAP_FAILED);
    id<MTLDevice>d=MTLCreateSystemDefaultDevice();OK(d&&d.hasUnifiedMemory);
    id<MTLBuffer>dst=[d newBufferWithBytesNoCopy:m length:LEN options:MTLResourceStorageModeShared deallocator:nil];
    id<MTLBuffer>inbox=[d newBufferWithLength:IN options:MTLResourceStorageModeShared];
    OK(dst&&dst.contents==m&&inbox);
    uint32_t *vals=(uint32_t*)inbox.contents;for(int i=0;i<512;i++)vals[i]=0;
    NSError *e=nil;
    NSString*s=[NSString stringWithContentsOfFile:[NSString stringWithUTF8String:argv[1]] encoding:NSUTF8StringEncoding error:&e];OK(s);
    id<MTLLibrary>lib=[d newLibraryWithSource:s options:nil error:&e];
    if(!lib){fprintf(stderr,"%s\n",e.localizedDescription.UTF8String);return 72;}
    id<MTLComputePipelineState>ps=[d newComputePipelineStateWithFunction:[lib newFunctionWithName:@"trial"] error:&e];OK(ps);
    id<MTLCommandQueue>q=[d newCommandQueue];id<MTLSharedEvent>event=[d newSharedEvent];OK(q&&event&&!event.signaledValue);
    id<MTLCommandBuffer>a=[q commandBuffer];OK(a);
    encode(a,ps,dst,inbox,0,mode);[a commit];done(a);OK(!msync(m,LEN,MS_SYNC));
    id<MTLCommandBuffer>b=[q commandBuffer];OK(b);
    [b encodeWaitForEvent:event value:1];encode(b,ps,dst,inbox,1,mode);[b commit];
    printf("PENDING %s\n",d.name.UTF8String);
    int n=0;
    while(n<IN){
        struct pollfd p={.fd=0,.events=POLLIN};
        if(poll(&p,1,1400)!=1)break;
        ssize_t k=read(0,((char*)vals)+n,IN-n);
        if(k<=0)break;
        n+=(int)k;
    }
    if(n!=IN)for(int i=0;i<512;i++)vals[i]=4095;
    event.signaledValue=1;done(b);OK(n==IN);OK(!msync(m,LEN,MS_SYNC));close(fd);
    puts("DRAINED");return 0;
}}
