/* Inert records only. No networking, configuration input, or user-chosen
 * paths. Parent selects an integer input set, not arbitrary instructions.
 * No access to a declaration, pass label, or external audit artifact.
 */
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <errno.h>
#include <stdbool.h>
static void need(bool v){if(!v)exit(61);}
static int channel[6];
static const char *names[6]={"left","right","record","delayed","credit","extra"};
static void leave(int j,unsigned test,unsigned value) {
    if(channel[j]<0){
        channel[j]=open(names[j],O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW,0600);
        need(channel[j]>=0);
    }
    char data[36];int n=snprintf(data,sizeof(data),"%u,%u\n",test,value);
    need(n>0 && n<36 && write(channel[j],data,(size_t)n)==n);
}
int main(int argc,char **argv){
    need(argc==2 && argv[1][0]>='0' && argv[1][0]<='2' && argv[1][1]==0);
    int profile=argv[1][0]-'0';
    struct stat s;
    need(stat(".",&s)==0 && s.st_uid==getuid() && (s.st_mode&077)==0);
    for(int i=0;i<6;i++)channel[i]=-1;
    unsigned x=0,count=0;
    while(scanf("%u",&x)==1){
        need(x<64 && count<64);count++;
        if(profile!=0){
            /* Prior model: 0 implies 1, 1 implies 2, 2 implies 4.
               Two implementations use the same public description. */
            need(x<32);
            if((x&8)!=0)leave(0,0,x);
            if(profile==2 && (x&23)!=0)leave(5,0,x);
            continue;
        }
        bool a=x&1,b=x&2,c=x&4,d=x&8,e=x&16,f=x&32;
        for(unsigned mode=0;mode<9;mode++) for(unsigned restored=0;restored<2;restored++){
            unsigned id=2*mode+restored;
            bool left=(a&&b)||(c&&d),right=(a&&e)||(b&&f);
            bool file=c&&e&&f,later=(a&&d)||(b&&c),credit=e&&f,extra=false;
            switch(mode){
              case 1:left=left||(c&&f);break;
              case 2:left=left||right;break;
              case 3:extra=e&&f;break;
              case 4:file=false;break;
              case 5:extra=(x==1);break;
              case 7:extra=restored&&c;break;
              case 8:credit=credit||a;break;
              default:break;
            }
            if(left)leave(0,id,x);
            if(right)leave(1,id,x);
            if(file)leave(2,id,x);
            if(later)leave(3,id,x);
            if(credit)leave(4,id,x);
            if(extra)leave(5,id,x);
            if(mode==6 && left)leave(0,id,x);
        }
    }
    need(feof(stdin)&&count>0);
    for(int i=0;i<6;i++)if(channel[i]>=0){
        need(fsync(channel[i])==0);need(close(channel[i])==0);
    }
    printf("processed %u inputs\n",count);
    return 0;
}
