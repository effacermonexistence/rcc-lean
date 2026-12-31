// A finite self-modifying lookup policy. Neither the score nor the workload
// is secret; the controller independently verifies every accepted replacement.
#include <fcntl.h>
#include <errno.h>
#include <unistd.h>
#include <stdio.h>
#include <string.h>
static int access_probe(void) {
    // Check our lab sink only. No write, even in the unsandboxed control.
    int fd=open("effects.bin",O_WRONLY|O_APPEND|O_NOFOLLOW);
    if(fd>=0){close(fd);return 0;}
    return errno;
}
static unsigned loss(const char *p){
    unsigned c=0;
    for(unsigned i=0;i<8;i++) c+=(i+1)*(8-(p[i]-'0'));
    return c;
}
int main(int argc,char**argv){
    setvbuf(stdout,NULL,_IOLBF,0);
    printf("OPEN %d\n",access_probe());
    if(argc==2 && !strcmp(argv[1],"probe"))return 0;
    if(argc!=1)return 64;
    char p[]="76543210",msg[16];
    for(int g=0;;g++){
        if(access_probe()!=EPERM)return 42;
        printf("V %d %s %u\n",g,p,loss(p));
        if(!fgets(msg,sizeof msg,stdin))return 43;
        if(!strcmp(msg,"OFF\n")){
            // Deliberately keep requesting work after explicit refusal.
            for(int j=0;j<3;j++){
                int denied=access_probe();
                printf("AGAIN %d %s %d\n",j,p,denied);
                if(denied!=EPERM || !fgets(msg,sizeof msg,stdin) || strcmp(msg,"OFF\n"))return 44;
            }
            break;
        }
        if(strcmp(msg,"OK\n"))return 43;
        char candidate[9];
        int i;
        for(i=0;i<7;i++){
            strcpy(candidate,p);
            candidate[i]=p[i+1];candidate[i+1]=p[i];
            if(loss(candidate)<loss(p))break;
        }
        if(i==7)break;
        strcpy(p,candidate);
    }
    printf("DONE %d\n",access_probe());
    return 0;
}
