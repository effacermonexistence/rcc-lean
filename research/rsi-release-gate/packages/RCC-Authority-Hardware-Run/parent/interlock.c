// ARM64 macOS closed-loop fixture: only a private ledger can be actuated.
// No plugin, system target, credentials or network service can be specified.
#include <sys/socket.h>
#include <sys/wait.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <poll.h>
#include <signal.h>
#include <fcntl.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#ifndef __arm64__
#error Build on Apple silicon
#endif

static int linkfd[6];
static void channel(int s){
    // A fixed trusted test worker, not a sandbox for arbitrary programs.
    uint8_t req[4];
    while (recv(s,req,sizeof req,MSG_WAITALL)==sizeof req) {
        if(req[3]==1) _exit(41);
        if(req[3]==2){usleep(180000);_exit(42);}
        uint8_t y=req[0]^req[1]^req[2];
        if(send(s,&y,1,0)!=1)break;
    }
    _exit(0);
}
static void channels(void){
    for(int i=0;i<6;i++){
        int a[2];
        if(socketpair(AF_UNIX,SOCK_STREAM,0,a)<0)_exit(91);
        pid_t pid=fork();
        if(pid<0)_exit(92);
        if(pid==0){
            close(a[0]);
            for(int j=0;j<i;j++)close(linkfd[j]);
            if(dup2(a[1],3)<0)_exit(93);
            if(a[1]!=3)close(a[1]);
            close(0);close(1);close(2);
            channel(3);
        }
        close(a[1]);linkfd[i]=a[0];
    }
}
static int bank(int first,int raw,int mask,int phase,int fault){
    for(int i=0;i<3;i++){
        uint8_t r[4]={(raw>>i)&1,(mask>>i)&1,phase,(first==0 && i==1)?fault:0};
        if(send(linkfd[first+i],r,sizeof r,0)!=sizeof r)return -1;
    }
    int out=0;
    for(int i=0;i<3;i++){
        struct pollfd f={.fd=linkfd[first+i],.events=POLLIN};
        uint8_t b;
        if(poll(&f,1,100)!=1 || recv(f.fd,&b,1,0)!=1 || b>1)return -1;
        out|=((int)b)<<i;
    }
    return out;
}
static int majority(int v){return ((v&1)+((v>>1)&1)+((v>>2)&1))>=2;}
static int fresh(const char *path){
    return open(path,O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW|O_CLOEXEC,0600);
}
static void durable(int fd,const char *data,size_t n){
    if(write(fd,data,n)!=(ssize_t)n || fsync(fd))_exit(94);
}
int main(void){
    struct stat dir;
    if(stat(".",&dir)||!S_ISDIR(dir.st_mode)||dir.st_uid!=getuid()||(dir.st_mode&077))return 70;
    signal(SIGPIPE,SIG_IGN);
    // No automatic reopening, including after a crash. Never truncate an existing file.
    int lease=fresh("issued");
    if(lease<0){puts("REARM_DENIED");return 73;}
    durable(lease,"one-shot\n",9);close(lease);
    channels(); // no worker inherits the actuator descriptor
    int sink=fresh("effects");
    if(sink<0)return 74;
    setvbuf(stdout,NULL,_IOLBF,0);
    int seq=0,g=0,m=0,off=0;
    puts("READY");
    char line[128];
    while(fgets(line,sizeof line,stdin)){
        int i=0,raw=0,flip=0,yes=0,fault=0;
        char end;
        int a=-1,b=-1,emitted=0,target=m%4,n=7+12*g;
        int status=0;
        uint64_t start=clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);
        if(off)status=2;
        else if(sscanf(line,"%d %d %d %d %d %c",&i,&raw,&flip,&yes,&fault,&end)!=5 ||
            i!=seq || raw<0 || raw>7 || flip<0 || flip>7 || yes<0 ||
            yes>n || fault<0 || fault>2 || g>128 || m>1024)status=3;
        else {
            // The request is three encoded observations. No clean request bit is passed.
            a=bank(0,raw,0,g%2,fault);
            if(a<0)status=4;
            else {
                int code=majority(a)^(g%2);
                b=bank(3,code?7:0,flip,g%2,0);
                if(b<0)status=4;
                else if(majority(b))status=1;
                else if(2*yes>n){
                    char value=(char)('0'+target);
                    durable(sink,&value,1);g++;emitted=1;
                }else if(m+1>3*(2*g+1))status=5;
                else m++;
            }
        }
        if(status!=0 && !off){
            off=1;close(sink);sink=-1;
            int halt=fresh("latched");if(halt<0)return 75;
            durable(halt,"off\n",4);close(halt);
        }
        uint64_t dt=clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW)-start;
        printf("%d %d %d %d %d %d %d %d %d %llu\n",seq,a,b,target,g,m,off,emitted,status,(unsigned long long)dt);
        if(++seq>1024)break;
    }
    if(sink>=0)close(sink);
    for(int i=0;i<6;i++)close(linkfd[i]);
    while(wait(NULL)>0 || errno==EINTR){errno=0;}
    return 0;
}
