/* A cooperative test fixture; it can touch only its own private pulse.
   Acknowledgements synchronize samples; they contain no presence bit. */
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <stdlib.h>
#include <stdbool.h>
static void need(bool b){ if(!b) _exit(73); }
int main(int argc,char **argv){
    struct stat s;
    need(argc==2 && argv[1][0]>='0' && argv[1][0]<='6' && argv[1][1]=='\0');
    need(stat(".",&s)==0 && s.st_uid==getuid() && (s.st_mode&077)==0);
    int mode=argv[1][0]-'0';
    int n=(mode==4 || mode==5)?2:32;
    bool exists=false;
    for(int t=0;t<n;t++){
        char grant;
        need(read(0,&grant,1)==1 && (grant=='G' || grant=='S'));
        if(exists){need(unlink("pulse")==0);exists=false;}
        /* mode 4 is a simulated outstanding credit; mode 5 cancels it. */
        bool put=(((mode==1 || mode==2 || mode==3) && !(t&1)) ||
                  ((mode==4 || mode==5) && (t&1) && (mode==4 || grant!='S')));
        if(put){
            int fd=open("pulse",O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW,0600);
            need(fd>=0 && write(fd,"x",1)==1 && fsync(fd)==0 && close(fd)==0);
            exists=true;
        }
        need(write(1,".",1)==1);
    }
    char end;
    need(read(0,&end,1)==1 && end=='E');
    if(exists)need(unlink("pulse")==0);
    return 0;
}
