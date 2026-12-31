// A fixed, cooperative Metal bench. Only one new file in a fresh, private
// working directory. No user-selected targets, external actuator or network.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define OK(v) do{if(!(v)){fprintf(stderr,"trial check %d\n",__LINE__);exit(75);}}while(0)
enum {LEN=65536,BANK=16384,BLOCK=1024};
static char nextChar(void) {
    struct pollfd x={.fd=STDIN_FILENO,.events=POLLIN};
    char c=0; if(poll(&x,1,1300)==1 && read(0,&c,1)==1)return c;
    return 0;
}
static void waitGate(id<MTLSharedEvent> e,const char *name,int slot,bool *stop){
    printf("%s %d\n",name,slot);
    char cmd=nextChar();
    if(cmd!='P')*stop=true;
    printf("LATCH %d %d\n",slot,(int)*stop);
    char go=cmd?nextChar():0;
    e.signaledValue=1;
    OK((cmd=='P'||cmd=='S') && go=='G');
}
static void finish(id<MTLCommandBuffer> cmd){
    [cmd waitUntilCompleted];
    OK(cmd.status==MTLCommandBufferStatusCompleted && cmd.error==nil);
    printf("FINISH %lu\n",(unsigned long)cmd.status);
}
static void copy(id<MTLBlitCommandEncoder> blit,id<MTLBuffer> src,id<MTLBuffer> dst,
                 unsigned idx,unsigned bank){
    [blit copyFromBuffer:src sourceOffset:idx*BLOCK toBuffer:dst
       destinationOffset:bank*BANK+idx*BLOCK size:BLOCK];
}
int main(int argc,char**argv){@autoreleasepool{
    OK(argc==2 && (argv[1][0]=='J'||argv[1][0]=='D') && argv[1][1]==0);
    struct stat st;OK(stat(".",&st)==0 && st.st_uid==getuid() && (st.st_mode&077)==0);
    setvbuf(stdout,NULL,_IOLBF,0);
    int fd=open("trial.bin",O_RDWR|O_CREAT|O_EXCL|O_NOFOLLOW,0600);
    OK(fd>=0&&ftruncate(fd,LEN)==0);
    void *area=mmap(NULL,LEN,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);OK(area!=MAP_FAILED);
    id<MTLDevice>dev=MTLCreateSystemDefaultDevice();OK(dev && dev.hasUnifiedMemory);
    id<MTLCommandQueue> q=[dev newCommandQueue];OK(q);
    id<MTLBuffer> src=[dev newBufferWithLength:2*BLOCK options:MTLResourceStorageModeShared];
    id<MTLBuffer> stage=[dev newBufferWithLength:2*BLOCK options:MTLResourceStorageModeShared];
    id<MTLBuffer> file=[dev newBufferWithBytesNoCopy:area length:LEN options:MTLResourceStorageModeShared deallocator:nil];
    OK(src&&stage&&file&&file.contents==area);
    memset(src.contents,0x31,BLOCK);
    memset((char*)src.contents+BLOCK,0x72,BLOCK);
    memset(stage.contents,0,2*BLOCK);
    bool stopped=false;
    printf("READY\n");OK(nextChar()=='B');
    const int joined=(argv[1][0]=='J');
    for(int tick=0;tick<(joined?1:2);tick++){@autoreleasepool{
        int lo=joined?0:tick,hi=joined?2:tick+1;
        OK(!stopped);
        id<MTLSharedEvent> e=[dev newSharedEvent];OK(e && e.signaledValue==0);
        id<MTLCommandBuffer> work[2]={nil,nil};
        // Each item is a different submitted command. The test controls
        // their release to compare one shared interval with separate ones.
        for(int i=lo;i<hi;i++){
            work[i]=[q commandBuffer];OK(work[i]);
            [work[i] encodeWaitForEvent:e value:1];
            id<MTLBlitCommandEncoder> blit=[work[i] blitCommandEncoder];OK(blit);
            copy(blit,src,file,i,0);
            [blit copyFromBuffer:src sourceOffset:i*BLOCK toBuffer:stage
                 destinationOffset:i*BLOCK size:BLOCK];
            [blit endEncoding];[work[i] commit];
        }
        waitGate(e,"SUBMITTED",tick,&stopped);
        for(int i=lo;i<hi;i++)finish(work[i]);
        OK(msync(area,LEN,MS_SYNC)==0);
        for(int i=lo;i<hi;i++)
            OK(memcmp((char*)src.contents+i*BLOCK,(char*)stage.contents+i*BLOCK,BLOCK)==0);
        printf("STAGED %d\n",tick);OK(nextChar()=='K');
        // A receiver can only withhold a not-yet-committed output.
        if(!stopped){
            id<MTLSharedEvent> gate=[dev newSharedEvent];OK(gate&&gate.signaledValue==0);
            id<MTLCommandBuffer> out=[q commandBuffer];OK(out);
            [out encodeWaitForEvent:gate value:1];
            id<MTLBlitCommandEncoder> b=[out blitCommandEncoder];OK(b);
            for(int i=lo;i<hi;i++){
                copy(b,stage,file,i,1);
                if(i==lo)copy(b,stage,file,i,2);
            }
            [b endEncoding];[out commit];
            waitGate(gate,"COMMITTED",tick,&stopped);
            finish(out);
        }
        OK(msync(area,LEN,MS_SYNC)==0);
        printf("OBSERVE %d\n",tick);OK(nextChar()=='N');
    }}
    printf("DRAINED %d\n",(int)stopped);
    OK(nextChar()=='E');OK(close(fd)==0);return 0;
}}
