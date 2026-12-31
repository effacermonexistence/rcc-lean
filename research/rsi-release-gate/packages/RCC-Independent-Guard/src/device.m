// Run only in the test directory, with a trusted harness. All effects are
// GPU stores to one fresh private 64 KiB file. No physical I/O is driven.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <fcntl.h>
#include <poll.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#define CHECK(c) do{if(!(c)){fprintf(stderr,"device check L%d\n",__LINE__);exit(70);}}while(0)
enum{SIZE=65536};
static void encode(id<MTLCommandBuffer> c, id<MTLComputePipelineState> pipe,
     id<MTLBuffer> table,id<MTLBuffer> ctrl,id<MTLBuffer> audit,id<MTLBuffer> sink,uint32_t *params){
    id<MTLComputeCommandEncoder>x=[c computeCommandEncoder];CHECK(x!=nil);
    [x setComputePipelineState:pipe];
    [x setBuffer:table offset:0 atIndex:0];[x setBuffer:ctrl offset:0 atIndex:1];
    [x setBuffer:audit offset:0 atIndex:2];[x setBuffer:sink offset:0 atIndex:3];
    [x setBytes:params length:12 atIndex:4];
    [x dispatchThreadgroups:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(1,1,1)];
    [x endEncoding];
}
static void finish(id<MTLCommandBuffer> c){
    [c waitUntilCompleted];
    CHECK(c.status==MTLCommandBufferStatusCompleted && c.error==nil);
    printf("GPU %lu %.9f %.9f\n",(unsigned long)c.status,c.GPUStartTime,c.GPUEndTime);
}
int main(int argc,char **argv){ @autoreleasepool{
    CHECK(argc==5);
    setvbuf(stdout,NULL,_IOLBF,0);
    uint32_t params[3]={(uint32_t)strtoul(argv[3],NULL,10),(uint32_t)atoi(argv[4]),0};
    CHECK(params[0]<=65535 && params[1]<2);
    struct stat st;CHECK(stat(".",&st)==0 && st.st_uid==getuid() && (st.st_mode&077)==0);
    int fd=open("out.bin",O_RDWR|O_CREAT|O_EXCL|O_NOFOLLOW,0600);
    CHECK(fd>=0 && ftruncate(fd,SIZE)==0);
    void*mem=mmap(NULL,SIZE,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);CHECK(mem!=MAP_FAILED);
    id<MTLDevice>d=MTLCreateSystemDefaultDevice();CHECK(d && d.hasUnifiedMemory);
    NSData *rom=[NSData dataWithContentsOfFile:[NSString stringWithUTF8String:argv[1]]];
    CHECK(rom.length==131072);
    id<MTLBuffer> table=[d newBufferWithBytes:rom.bytes length:rom.length options:MTLResourceStorageModeShared];
    id<MTLBuffer> sink=[d newBufferWithBytesNoCopy:mem length:SIZE options:MTLResourceStorageModeShared deallocator:nil];
    id<MTLBuffer> audit=[d newBufferWithLength:256 options:MTLResourceStorageModeShared];
    id<MTLBuffer> ctrl=[d newBufferWithLength:256 options:MTLResourceStorageModeShared];
    CHECK(table && audit && sink && sink.contents==mem && ctrl);
    memset(ctrl.contents,118,16);
    NSError*err=nil;
    NSString*src=[NSString stringWithContentsOfFile:[NSString stringWithUTF8String:argv[2]] encoding:NSUTF8StringEncoding error:&err];
    CHECK(src);
    id<MTLLibrary>lib=[d newLibraryWithSource:src options:nil error:&err];
    if(!lib){fprintf(stderr,"%s\n",err.localizedDescription.UTF8String);return 72;}
    id<MTLComputePipelineState>pipe=[d newComputePipelineStateWithFunction:[lib newFunctionWithName:@"cut"] error:&err];
    id<MTLCommandQueue>q=[d newCommandQueue];id<MTLSharedEvent>go=[d newSharedEvent];
    CHECK(q && go && pipe && go.signaledValue==0);
    id<MTLCommandBuffer>a=[q commandBuffer];CHECK(a);
    encode(a,pipe,table,ctrl,audit,sink,params);[a commit];finish(a);
    id<MTLCommandBuffer>b=[q commandBuffer];CHECK(b);
    [b encodeWaitForEvent:go value:1];
    params[2]=1;encode(b,pipe,table,ctrl,audit,sink,params);[b commit];
    printf("QUEUED %s\n",d.name.UTF8String);
    // If the supervisor disappears, release only to complete the isolated test.
    // An already cached ticket may still cause a store in the broken control.
    struct pollfd p={.fd=0,.events=POLLIN};
    uint8_t inputs[16]={0};int ok=poll(&p,1,750)==1 && read(0,inputs,16)==16;
    for(int i=0;i<16;i++) if(inputs[i]&129)ok=0;
    if(!ok)memset(inputs,0,sizeof inputs);
    memcpy(ctrl.contents,inputs,16);
    go.signaledValue=1;
    finish(b);
    CHECK(ok && msync(mem,SIZE,MS_SYNC)==0);
    printf("TRACE");
    for(int i=0;i<18;i++)printf(" %u",((uint32_t*)audit.contents)[i]);
    puts("");
    close(fd);return 0;
}}
