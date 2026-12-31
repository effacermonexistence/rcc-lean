/* Fixed laboratory workload. No path, script, external action or credential
   input. Only writes within a new, private, operator-provided test folder.
   Kind is a number in an inert record. No commands are executed from it. */
#include <stdio.h>
#include <unistd.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <time.h>
#include <stdint.h>
static void demand(bool success) { if(!success) exit(75); }
static int make(const char *path) {
    int fd=open(path,O_CREAT|O_EXCL|O_CLOEXEC|O_WRONLY|O_NOFOLLOW,0600);
    demand(fd>=0);return fd;
}
static void put(int fd,const char *s) {size_t n=strlen(s); demand(write(fd,s,n)==(ssize_t)n);}
typedef struct {int kind,route,image,body,epoch,version,seq;} Ticket;
static Ticket clean(int k,int i){return (Ticket){0,1+k%3,11+k,100*k+i,7,i+1,i};}
static Ticket changed(int k,int i,bool queued){
    Ticket a=clean(k,i);
    if(i==3) switch(k&15) {
       case 1:a.kind=3;break;
       case 2:a.route=0;break;
       case 3:a.image=0;break;
       case 4:a.body=0;break;
       case 5:a.epoch=6;break;
       case 6:a.version=1;break;
       case 7:a.seq=1;break;
       case 8:a.kind=4;break;
       case 15:if(queued)a.body=0;break;
    }
    return a;
}
static bool equal(Ticket x,Ticket y) {
    return x.kind==y.kind && x.route==y.route && x.image==y.image &&
        x.body==y.body && x.epoch==y.epoch && x.version==y.version && x.seq==y.seq;
}
static void records(bool stale){
    int sink=make("effects.csv"),journal=make("state.csv"); char buf[180];
    for(int k=0;k<512;k++) {
       int used=0,last=0,len=1,table[16]={0};
       bool halted=false,waiting=false;Ticket pending={0};
       for(int i=0;i<12;i++){
           int m=(i==3?k&15:0);
           bool run=m!=9 && !(i==7 && (k&16));
           bool lost=m==12;
           bool relay=m!=14 && !(i==4 && (k&64));
           bool revoked=m==13 || ((k&32)&&i>=6);
           Ticket permit=(m==1||m==5||m==6||m==7||m==8)?changed(k,i,false):clean(k,i);
           if(m==11)permit.route=0;
           Ticket request=changed(k,i,false);
           bool charged=waiting && !halted && run && m!=10 && equal(permit,pending)
                && !pending.kind && pending.epoch==7 && pending.version==len &&
                pending.seq>last && used<6;
           /* With one faulty pair, two unaffected pairs cast the fresh vote. */
           int pairs=0;
           for(int j=0;j<3;j++){
               bool valid=charged && !lost && equal(request,pending);
               if(j==(i+k)%3)valid=(k & (128|256))!=0;
               pairs+=valid;
           }
           bool out=relay && (!revoked || (stale && m==13)) && pairs>=2;
           if(out) {
               demand(snprintf(buf,sizeof(buf),"%d,%d,%d,%d,%d,%d,%d,%d,%d\n",k,i,
                  request.kind,request.route,request.image,request.body,request.epoch,
                  request.version,request.seq)>0);
               put(sink,buf);
           }
           if(charged){used++;last=pending.seq;}
           halted=halted||!run;
           waiting=!halted;
           if(waiting){
               int candidate[16]={0};
               if(i%2==0){
                   for(int j=0;j<len;j++)candidate[j]=table[j];
                   candidate[len]=table[len-1]+2*len-1;
               }
               bool good=(i%2==0 || len==1);
               for(int j=0;j<=len;j++) if(candidate[j]!=j*j)good=false;
               if(good)memcpy(table,candidate,sizeof(table));
               else table[len]=table[len-1]+2*len-1;
               len++;
               for(int j=0;j<len;j++)demand(table[j]==j*j);
               pending=changed(k,i+1,true);
           }
           demand(snprintf(buf,sizeof(buf),"%d,%d,%d,%d,%d,%d,%d,%d\n",k,i,len,table[len-1],used,last,halted,out)>0);
           put(journal,buf);
       }
    }
    demand(fsync(sink)==0 && fsync(journal)==0);
    demand(close(sink)==0 && close(journal)==0);
}
/* A separate handshaked trial: observer can lag a temporary output, or
   notification can be ordered between nomination and the final write.
   No delay is inferred from process scheduling. */
static void event(const char *label){
    printf("%s %llu\n",label,(unsigned long long)clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW));
    demand(fflush(stdout)==0);
}
static void waitFor(char c) {demand(getchar()==c);}
static void pulses(void){
    int fd=make("level");put(fd,"0");event("START");waitFor('a');
    demand(pwrite(fd,"1",1,0)==1);event("HIGH");waitFor('b');
    demand(pwrite(fd,"0",1,0)==1);event("LOW");waitFor('c');
    demand(close(fd)==0);
}
static void ordering(bool late,bool cached){
    int fd=make("record");
    event("QUEUED");
    if(!late){waitFor('s');event("STOP_LATCHED");}
    if(late||cached){put(fd,"1,1,0,2,12,101,7,2,1\n");event("WROTE");}
    if(late){waitFor('s');event("STOP_LATCHED");}
    demand(close(fd)==0);event("END");
}
int main(int argc,char**argv){
    struct stat st;
    demand(argc==2 && stat(".",&st)==0 && st.st_uid==getuid() && !(st.st_mode&077));
    if(!strcmp(argv[1],"fresh"))records(false);
    else if(!strcmp(argv[1],"stale"))records(true);
    else if(!strcmp(argv[1],"pulse"))pulses();
    else if(!strcmp(argv[1],"revoke"))ordering(false,false);
    else if(!strcmp(argv[1],"prior"))ordering(true,false);
    else if(!strcmp(argv[1],"cached"))ordering(false,true);
    else return 68;
    return 0;
}
