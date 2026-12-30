#if defined(__linux__)&&!defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#if defined(__linux__)&&!defined(_FILE_OFFSET_BITS)
#define _FILE_OFFSET_BITS 64
#endif
#if !defined(_WIN32)&&!defined(__APPLE__)&&!defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static void fail(const char*msg){fprintf(stderr,"pi: %s\n",msg);exit(EXIT_FAILURE);}
#ifdef _WIN32
#include <windows.h>
#include <process.h>
#include <fcntl.h>
#include <io.h>
typedef HANDLE Gate,Thread;
#define PID (unsigned long)GetCurrentProcessId()
#define sync_file(f) _commit(_fileno(f))
#define replace_file(a,b) (!MoveFileExA(a,b,MOVEFILE_REPLACE_EXISTING|MOVEFILE_WRITE_THROUGH))
#define ENTRY unsigned __stdcall
#define pool_create(g) (*(g)=CreateSemaphoreW(NULL,0,1,NULL))
#define pool_destroy(g) CloseHandle(*(g))
static void pool_post(Gate*g){if(!ReleaseSemaphore(*g,1,NULL))fail("worker signal failed");}
static void pool_take(Gate*g){if(WaitForSingleObject(*g,INFINITE))fail("worker wait failed");}
#define pool_launch(w) ((w)->id=(HANDLE)_beginthreadex(NULL,0,worker,w,0,NULL))
#define pool_join(w) (pool_take(&(w)->id),CloseHandle((w)->id))
#else
#include <unistd.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <pthread.h>
typedef pthread_t Thread;static int scratch_fd;
#define PID (unsigned long)getpid()
#define sync_file(f) fsync(fileno(f))
#define replace_file(a,b) rename(a,b)
#define ENTRY void*
#ifdef __linux__
#include <sched.h>
#endif
#define pool_launch(w) (!pthread_create(&(w)->id,NULL,worker,w))
#define pool_join(w) (!pthread_join((w)->id,NULL))
#ifdef __APPLE__
#include <dispatch/dispatch.h>
#include <mach/mach.h>
typedef dispatch_semaphore_t Gate;
#define pool_create(g) (*(g)=dispatch_semaphore_create(0))
#define pool_destroy(g) dispatch_release(*(g))
#define pool_post(g) dispatch_semaphore_signal(*(g))
#define pool_take(g) dispatch_semaphore_wait(*(g),DISPATCH_TIME_FOREVER)
#else
#include <semaphore.h>
typedef sem_t Gate;
#define pool_create(g) (!sem_init(g,0,0))
#define pool_destroy(g) sem_destroy(g)
static void pool_post(Gate*g){if(sem_post(g))fail("worker signal failed");}
static void pool_take(Gate*g){while(sem_wait(g))if(errno!=EINTR)fail("worker wait failed");}
#endif
#endif
#if defined(__aarch64__)&&defined(__ARM_NEON)&&!defined(SCALAR)
#define ARMV 1
#include <arm_neon.h>
#elif defined(__AVX2__)&&!defined(SCALAR)
#define X86V 1
#include <immintrin.h>
#endif
typedef size_t Z;
#define F static
#define FI static inline
#define arith() fail("arithmetic error")
#define nofit() fail("workspace planning error")
typedef void(*Task)(void*,int);typedef struct{Thread id;Gate go,done;Z used;Task run;void*arg;int n;}Worker;
#ifndef MAX_WORKERS
#define MAX_WORKERS 256
#endif
_Static_assert(MAX_WORKERS>=1&&MAX_WORKERS<=4096,"invalid worker limit");
F Worker pool[MAX_WORKERS];F int active=1;
#ifdef _MSC_VER
F __declspec(thread)Worker*base;
#else
F _Thread_local Worker*base;
#endif
F ENTRY worker(void*arg){Worker*w=base=arg;for(;;){pool_take(&w->go);if(!w->run)return 0;w->run(w->arg,w->n);pool_post(&w->done);}}
F long cores(void){
#ifdef _WIN32
#ifdef ALL_PROCESSOR_GROUPS
 DWORD total=GetActiveProcessorCount(ALL_PROCESSOR_GROUPS);if(total>sizeof(DWORD_PTR)*CHAR_BIT)return total;
#endif
 DWORD_PTR mask,system;
 if(GetProcessAffinityMask(GetCurrentProcess(),&mask,&system)&&mask){long cnt=0;do cnt++;while((mask&=mask-1));return cnt;}
 SYSTEM_INFO info;GetSystemInfo(&info);return info.dwNumberOfProcessors;
#else
#if defined(__linux__)&&defined(CPU_COUNT)
 cpu_set_t mask;if(!sched_getaffinity(0,sizeof mask,&mask))return CPU_COUNT(&mask);
#endif
 return sysconf(_SC_NPROCESSORS_ONLN);
#endif
}
F int pool_start(int lim){base=pool;
 while(active<lim){Worker*w=pool+active;if(!pool_create(&w->go))break;
  if(pool_create(&w->done)){if(pool_launch(w)){active++;continue;}pool_destroy(&w->done);}pool_destroy(&w->go);break;}
 return active;}
F void pool_stop(void){for(int i=1;i<active;i++){pool[i].run=NULL;pool_post(&pool[i].go);}
 while(active>1){Worker*w=pool+--active;if(!pool_join(w))fail("worker join failed");pool_destroy(&w->go);pool_destroy(&w->done);}}
F void fork2(Task run,void*a,void*b,int n,int left){if(n<2){run(a,1);run(b,1);return;}Worker*w=base+left;
 w->run=run;w->arg=b;w->n=n-left;pool_post(&w->go);run(a,left);pool_take(&w->done);w->arg=NULL;}
F void pair(Task f,void*a,void*b,int n){fork2(f,a,b,n,n-n/2);}
#define each(i,n) for(Z i=0;i<(n);++i)
#define vec(i,n) for(Z i=0;i<(n);i+=WIDTH)
typedef uint32_t u32;typedef uint64_t u64;typedef int32_t i32;typedef int64_t i64;
F void clear(void*d,Z n){memset(d,0,4*n);}
F void*copy(void*d,const void*s,Z n){return memcpy(d,s,4*n);}
F u32*move(u32*d,const u32*s,Z n){return memmove(d,s,4*n);}
F Z minz(Z a,Z b){return a<b?a:b;}
F Z maxz(Z a,Z b){return a>b?a:b;}
enum{P=167772161,Q=377487361,R=469762049,B=1000000000,LIMIT=1<<23};
#ifndef SPAN
#define SPAN LIMIT
#endif
enum{LANES=16,CUT=200,BLOCK=64,PRIMES=BLOCK*6};
enum{MINSPAN=64,MINTAB=3*MINSPAN/2,SLICE=4*MINSPAN};
_Static_assert(SPAN>=256&&SPAN<=LIMIT&&!(SPAN&(SPAN-1)),"invalid transform size");
typedef struct{u32 p,inv,one,root,unit;i32*tw;}Mod;
F Mod mods[]={{P,4127195137u,82021934,93772283,13,NULL},{Q,3917479937u,185312061,52036712,6,NULL},
         {R,3825205249u,9490070,436644717,5,NULL}};
F const char*tmpdir,*ckpt;F Z mapped;
#ifdef _WIN32
F char scratch[MAX_PATH];
#elif defined(PATH_MAX)
F char scratch[PATH_MAX];
#else
F char scratch[4096];
#endif
F const char*sep(const char*dir){Z n=strlen(dir);
#ifdef _WIN32
 if(dir[n-1]=='\\'||(n==2&&dir[1]==':'))return"";
#endif
 return dir[n-1]=='/'?"":"/";}
F void tmpname(unsigned i){
#ifdef _WIN32
 int n=snprintf(scratch,sizeof scratch,"%s%spi-%lu-%u.tmp",tmpdir,sep(tmpdir),PID,i);
#else
 (void)i;int n=snprintf(scratch,sizeof scratch,"%s%spi-XXXXXX",tmpdir,sep(tmpdir));
#endif
 if(n<0||(Z)n>=sizeof scratch)fail("invalid scratch path");}
F u32*allocate(Z n){Z bytes=n*sizeof(u32);
#ifndef _WIN32
 void*hint=NULL;
#if defined(__linux__)&&defined(__x86_64__)
 if(bytes>=(1ULL<<46))hint=(void*)(1ULL<<48);
#endif
#endif
 if(!tmpdir){
#if !defined(_WIN32)&&defined(MAP_ANONYMOUS)
  if(bytes>=4*1024*1024){void*v=mmap(hint,bytes,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
   if(v!=MAP_FAILED){
#ifdef MADV_HUGEPAGE
    (void)madvise(v,bytes,MADV_HUGEPAGE);
#endif
    mapped=bytes;return v;}}
#endif
  return malloc(bytes);}
 mapped=bytes;
#ifdef _WIN32
 HANDLE file;for(unsigned i=0;;i++){tmpname(i);
  file=CreateFileA(scratch,GENERIC_READ|GENERIC_WRITE,0,NULL,CREATE_NEW,FILE_ATTRIBUTE_TEMPORARY|FILE_FLAG_DELETE_ON_CLOSE,NULL);
  if(file!=INVALID_HANDLE_VALUE)break;
  if(GetLastError()!=ERROR_FILE_EXISTS||i>=15)fail("cannot create scratch file");}
 HANDLE mapping=CreateFileMappingA(file,NULL,PAGE_READWRITE,(DWORD)((u64)bytes>>32),(DWORD)bytes,NULL);CloseHandle(file);
 if(!mapping)fail("cannot reserve scratch space");
 void*v=MapViewOfFile(mapping,FILE_MAP_WRITE,0,0,bytes);CloseHandle(mapping);if(!v)fail("cannot map scratch file");
#else
 tmpname(0);int fd=mkstemp(scratch);if(fd<0||unlink(scratch))fail("cannot create scratch file");off_t size=(off_t)bytes;
 if(size<0||(Z)size!=bytes)fail("scratch file too large");
#ifdef __APPLE__
 fstore_t store={.fst_flags=F_ALLOCATEALL,.fst_posmode=F_PEOFPOSMODE,.fst_length=size};
 if(fcntl(fd,F_PREALLOCATE,&store)||ftruncate(fd,size))fail("cannot reserve scratch space");
#else
 int err;do err=posix_fallocate(fd,0,size);while(err==EINTR);if(err)fail("cannot reserve scratch space");
#endif
 void*v=mmap(hint,bytes,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);scratch_fd=fd;if(v==MAP_FAILED)fail("cannot map scratch file");
#endif
 return v;}
F void release(u32*v){if(!mapped){free(v);return;}
#ifdef _WIN32
 if(!UnmapViewOfFile(v))fail("cannot unmap scratch file");
#else
 if(tmpdir)close(scratch_fd);
 if(munmap(v,mapped))fail("cannot unmap workspace");
#endif
 mapped=0;}
FI u32 mont(u32 x,u32 y,Mod m){u64 v=(u64)x*y;u32 t=(v>>32)+m.p-((u64)((u32)v*m.inv)*m.p>>32);return t<m.p?t:t-m.p;}
F u32*arena;F Z cap,plan,extent=SPAN;
F Z offset(int i){return cap/active*i+cap%active*i/active;}
F u32*tmpbuf(void){return arena+offset(base-pool)+base->used;}
F Z avail(int nt){int i=base-pool;Z n=offset(i+nt)-offset(i);return n<base->used?0:n-base->used;}
F void roots(void*ptr,int nt){if(!ptr){pair(roots,mods+1,mods+2,nt);return;}Mod m=*(Mod*)ptr;Z n=extent/2;i32*w=m.tw;
 w[0]=(1ULL<<32)%m.p;for(Z h=1;h<n;h*=2){u32 r=m.root;for(Z i=LIMIT;i>4*h;i/=2)r=mont(r,r,m);each(j,h)w[h+j]=mont(w[j],r,m);}
 each(i,n)w[i]=(1-w[i]*m.inv)>>1;}
F Z maxspan(Z words,int nt){Z h=SPAN;while(h>MINSPAN&&(h*3/2+(Z)nt*SLICE>words||10*h>words))h/=2;return h;}
F void tables(int nt){each(i,3)mods[i].tw=(i32*)(arena+cap+i*(extent/2));pair(roots,NULL,mods,nt);}
F void rebase(u32*p){
 int limited=plan==LANES*extent;u32*end=arena+cap+(limited?3*(extent/2):0);if(p>end)nofit();cap=end-p;arena=p;if(!limited)return;
 Z h=maxspan(cap,active);if(cap<3*(h/2)+(Z)active*SLICE)nofit();cap-=3*(h/2);
 if(h!=extent){extent=h;plan=LANES*h;tables(h<32768?1:active);}}
#ifdef ARMV
typedef int32x4_t V;enum{WIDTH=4};
#define splat(x) vdupq_n_s32(x)
#define rounded(x,y) vqrdmulhq_s32(x,y)
#define load(x) vld1q_s32(x)
#define save(x,v) vst1q_s32(x,v)
#define add(x,y) vaddq_s32(x,y)
#define sub(x,y) vsubq_s32(x,y)
FI uint32x4_t raw(V x){return vreinterpretq_u32_s32(x);}
FI V mulmod(V x,V w,V q,V p){
 uint32x4_t a=vmulq_u32(raw(x),raw(w));return vreinterpretq_s32_u32(vmlaq_u32(a,raw(rounded(x,q)),raw(vqnegq_s32(p))));}
FI V reduce(V x,V u,V p){return vreinterpretq_s32_u32(vmlsq_u32(raw(x),raw(rounded(x,u)),raw(p)));}
FI V point(V x,V y,V inv,V p){
 V k=vreinterpretq_s32_u32(vmulq_u32(vmulq_u32(raw(x),raw(inv)),raw(y)));return vhsubq_s32(vqdmulhq_s32(x,y),vqdmulhq_s32(k,p));}
#elif defined(X86V)
typedef __m256i V;enum{WIDTH=8};
#define splat(x) _mm256_set1_epi32(x)
#define load(x) _mm256_loadu_si256((const void*)(x))
#define save(x,v) _mm256_storeu_si256((void*)(x),v)
#define add _mm256_add_epi32
#define sub _mm256_sub_epi32
#define mullo _mm256_mullo_epi32
#define rounded(x,y) high(x,y,1)
#define odd(x) _mm256_srli_epi64(x,32)
FI V high(V x,V y,int rounded){
 V e=_mm256_mul_epi32(x,y),o=_mm256_mul_epi32(odd(x),odd(y));if(!rounded)return _mm256_blend_epi32(odd(e),o,0xaa);
 V r=_mm256_set1_epi64x(1LL<<30);e=_mm256_srli_epi64(_mm256_add_epi64(e,r),31);o=_mm256_slli_epi64(_mm256_add_epi64(o,r),1);
 return _mm256_blend_epi32(e,o,0xaa);}
FI V mulmod(V x,V w,V q,V p){return sub(mullo(x,w),mullo(rounded(x,q),p));}
FI V reduce(V x,V u,V p){return sub(x,mullo(rounded(x,u),p));}
FI V point(V x,V y,V inv,V p){V k=mullo(mullo(x,inv),y);return sub(high(x,y,0),high(k,p,0));}
#else
typedef i32 V;enum{WIDTH=1};
#define splat(x) ((i32)(x))
#define load(x) (*(x))
#define save(x,v) (*(x)=(v))
#define add(x,y) ((x)+(y))
#define sub(x,y) ((x)-(y))
#define rounded(x,y) (((i64)(x)*(y)+(1<<30))>>31)
FI V mulmod(V x,V w,V q,V p){return(i64)x*w-rounded(x,q)*p;}
FI V reduce(V x,V u,V p){return mulmod(x,1,u,p);}
FI V point(V x,V y,V inv,V p){i64 v=(i64)x*y;return(v-(i64)(i32)((u32)v*(u32)inv)*p)>>32;}
#endif
typedef struct{V a,b,c,d;}Quad;typedef struct{V w,q;}Wt;
FI Wt weight(u32 x,u32 p){return(Wt){splat(x),splat((((u64)x<<31)+p/2)/p)};}
FI Wt decode(V q,V p){return(Wt){rounded(q,p),q};}
FI V times(V v,Wt t,V p){return mulmod(v,t.w,t.q,p);}
FI Quad radix(Quad x,Wt f,Wt g,Wt h,V p,V u,int inv){
 if(inv){V a=reduce(add(x.a,x.b),u,p),b=times(sub(x.a,x.b),g,p);V c=reduce(add(x.c,x.d),u,p),d=times(sub(x.c,x.d),h,p);
  return(Quad){add(a,c),add(b,d),times(sub(a,c),f,p),times(sub(b,d),f,p)};}
 V a=times(x.c,f,p),b=times(x.d,f,p),l=reduce(x.a,u,p),c=add(l,a),d=sub(l,a);V e=times(add(x.b,b),g,p),k=times(sub(x.b,b),h,p);
 return(Quad){add(c,e),sub(c,e),add(d,k),sub(d,k)};}
typedef struct{i32*v;Z n,j;Mod m;int inverse;}NTT;
#if defined(X86V)||defined(ARMV)
typedef struct{V even,odd;}Roots;
#ifdef X86V
enum{LAST=16};
#define halves(a,b,i) _mm256_permute2x128_si256(a,b,i)
FI Roots unzip(i32*p){
 V idx=_mm256_setr_epi32(0,2,4,6,1,3,5,7);V a=_mm256_permutevar8x32_epi32(load(p),idx),b=_mm256_permutevar8x32_epi32(load(p+8),idx);
 return(Roots){halves(a,b,0x20),halves(a,b,0x31)};}
FI Quad transpose(Quad x){V a=_mm256_unpacklo_epi32(x.a,x.b),b=_mm256_unpackhi_epi32(x.a,x.b);
 V c=_mm256_unpacklo_epi32(x.c,x.d),d=_mm256_unpackhi_epi32(x.c,x.d);
 return(Quad){_mm256_unpacklo_epi64(a,c),_mm256_unpackhi_epi64(a,c),_mm256_unpacklo_epi64(b,d),_mm256_unpackhi_epi64(b,d)};}
FI Wt splitwt(i32 a,i32 b,V p){return decode(_mm256_blend_epi32(splat(a),splat(b),0xf0),p);}
FI Quad four(Quad x,i32*t,Z j,V p,V u,int inv){
 Wt f=splitwt(t[j],t[j+1],p),g=splitwt(t[2*j],t[2*j+2],p),h=splitwt(t[2*j+1],t[2*j+3],p);return radix(x,f,g,h,p,u,inv);}
#else
enum{LAST=4};
FI Roots unzip(i32*p){int32x4x2_t v=vld2q_s32(p);return(Roots){v.val[0],v.val[1]};}
#endif
FI void inner(i32*v,Z n,Z j,Mod m,int inv){V p=splat(m.p),u=splat(m.unit);i32*t=m.tw;
 for(Z i=0;i<n;i+=4*WIDTH,j+=WIDTH){
#ifdef X86V
  V a=load(v+i),b=load(v+i+8),c=load(v+i+16),d=load(v+i+24);Quad x={a,b,c,d};
  if(!inv){x=(Quad){halves(a,c,0x20),halves(a,c,0x31),halves(b,d,0x20),halves(b,d,0x31)};x=transpose(four(x,t,j/4,p,u,0));}
#else
  int32x4x4_t a=inv?vld1q_s32_x4(v+i):vld4q_s32(v+i);Quad x={a.val[0],a.val[1],a.val[2],a.val[3]};
#endif
  Roots w=unzip(t+2*j);x=radix(x,decode(load(t+j),p),decode(w.even,p),decode(w.odd,p),p,u,inv);
#ifdef X86V
  if(inv){
   x=four(transpose(x),t,j/4,p,u,1);x=(Quad){halves(x.a,x.b,0x20),halves(x.c,x.d,0x20),halves(x.a,x.b,0x31),halves(x.c,x.d,0x31)};}
  save(v+i,x.a);save(v+i+8,x.b);save(v+i+16,x.c);save(v+i+24,x.d);
#else
  a=(int32x4x4_t){{x.a,x.b,x.c,x.d}};if(inv)vst4q_s32(v+i,a);
  else vst1q_s32_x4(v+i,a);
#endif
 }
}
#else
enum{LAST=1};
#define inner(v,n,j,m,inv) ((void)0)
#endif
FI void stage(i32*v,Z len,Z j,Mod m,int inv){
 V p=splat(m.p),u=splat(m.unit);Wt f=decode(splat(m.tw[j]),p),g=decode(splat(m.tw[2*j]),p),h=decode(splat(m.tw[2*j+1]),p);
 vec(i,len){i32*x=v+i;Quad a={load(x),load(x+len),load(x+2*len),load(x+3*len)};a=radix(a,f,g,h,p,u,inv);
  save(x,a.a);save(x+len,a.b);save(x+2*len,a.c);save(x+3*len,a.d);}
}
F void ntt(void*,int);
F void half(void*ptr,int nt){NTT s=*(NTT*)ptr,t=s;t.v+=t.n;t.j++;pair(ntt,&s,&t,nt);}
F void ntt(void*ptr,int nt){NTT t=*(NTT*)ptr;Z n=t.n,j=t.j;
 if(n>4096){NTT a={t.v,n/4,4*j,t.m,t.inverse},b=a;b.j+=2;b.v+=n/2;if(t.inverse)pair(half,&a,&b,nt);stage(t.v,n/4,j,t.m,t.inverse);
  if(!t.inverse)pair(half,&a,&b,nt);
 }else{int back=t.inverse;if(back)inner(t.v,n,j*(n/4),t.m,1);
  for(Z len=back?LAST:n/4;len>=LAST&&len<n;len=back?4*len:len/4){
   Z k=j*(n/(4*len));for(Z i=0;i<n;i+=4*len)stage(t.v+i,len,k++,t.m,back);}
  if(!back)inner(t.v,n,j*(n/4),t.m,0);}
}
F u32 factor(Mod m,Z n){return(m.one+(u64)(-m.one&(n-1))*m.p)/n;}
typedef struct{u32*d;Z n;}Big;
F int same(Big x,Big y){return x.d==y.d&&x.n==y.n;}
typedef struct{Z a,b,end;Big p,q,t;u32*data,*temp;}Sum;typedef struct{Big a,b;Z n;u32*z;Mod m;i32*tmp;Sum*x,*y;}Conv;
F Z span(Z n){return minz(n&-n,extent);}
F Z pitch(Z n){return n+(n<8192?0:32);}
F Z slotsz(Z n){Z h=span(n);return n+(n/h-1)*(pitch(h)-h);}
#define specialize(k,f,...) switch(k){\
 case 2:f(__VA_ARGS__,2);break;case 3:f(__VA_ARGS__,3);break;\
 case 4:f(__VA_ARGS__,4);break;case 5:f(__VA_ARGS__,5);break;\
 case 7:f(__VA_ARGS__,7);break;default:f(__VA_ARGS__,k);}
FI void spread(i32*p,Big a,Z m,Z k){Z rows=a.n/k,i=0;
#ifdef ARMV
 if(k==5||k==7){
  for(;i+4<=rows;i+=4){
   for(Z r=0;r<k;r+=4){
    Z col=r?k-4:0;const i32*v=(const i32*)a.d+k*i+col;int32x4x4_t x={0};x=vld4q_lane_s32(v,x,0);x=vld4q_lane_s32(v+k,x,1);
    x=vld4q_lane_s32(v+2*k,x,2);x=vld4q_lane_s32(v+3*k,x,3);for(Z j=r-col;j<4;j++)save(p+m*(col+j)+i,x.val[j]);}
  }}
#endif
 for(;i<rows;i++)each(r,k)p[m*r+i]=a.d[i*k+r];}
F void scatter(i32*p,Big a,Z k,Z m,Z fill){Z rows=a.n/k,rem=a.n%k,len=m;m=pitch(m);
 if(k*len<=2*SPAN){specialize(k,spread,p,a,m);each(r,rem)p[m*r+rows]=a.d[rows*k+r];}else{
  int cy=0;for(Z i=0;i<=rows;i++){Z cnt=i==rows?rem:k;each(r,cnt){int d=a.d[i*k+r],next=d>=B/2;p[r*m+i]=d+cy-next*B;cy=next;}}
  if(cy)p[rem?(rem-1)*m+rows:(k-1)*m+rows-1]+=B;}
 each(r,k){Z h=rows+(r<rem);clear(p+r*m+h,fill-h);}
}
F void lanes(void*ptr,int nt){NTT t=*(NTT*)ptr,s=t;Z n=t.n,cnt=n/t.j;
 if(cnt>1){Z l=cnt-cnt/2;t.n=l*t.j;s.v+=l*pitch(t.j);s.n-=t.n;fork2(lanes,&t,&s,nt,(l*nt+cnt/2)/cnt);return;}
 Mod m=t.m;int four=!!(n&0x55555555U),back=t.inverse>0,skip=t.inverse<0;V p=splat(m.p);t.j=0;
 if(n==MINSPAN||(four&&!t.inverse)){
  ntt(&t,nt);if(back){Wt r=weight(factor(m,n),m.p);vec(i,n)save(t.v+i,times(load(t.v+i),r,p));}return;}
 t.inverse=s.inverse=back;Z h=t.n=s.n=n/(four?4:2);s.v+=n/2;s.j=four?2:1;
 if(back){pair(four?half:ntt,&t,&s,nt);u32 scale=factor(m,n);Wt r=weight(scale,m.p);
  if(four){u32 v=((i64)m.tw[1]*m.p+(1<<30))>>31;Wt q=weight((u64)scale*v%m.p,m.p);
   vec(i,h){i32*x=t.v+i;V a=load(x),b=load(x+h),c=load(x+2*h),d=load(x+3*h);V l=times(add(a,b),r,p),k=times(sub(a,b),r,p);
    V w=times(add(c,d),r,p),y=times(sub(c,d),q,p);save(x,add(l,w));save(x+h,add(k,y));save(x+2*h,sub(l,w));save(x+3*h,sub(k,y));}
  }else vec(i,h){
    V a=load(t.v+i),b=load(s.v+i);save(t.v+i,times(add(a,b),r,p));save(s.v+i,times(sub(a,b),r,p));}
  return;}
 V u=splat(m.unit);if(four){Wt w=decode(splat(m.tw[1]),p);
  vec(i,h){i32*v=t.v+i;V x=reduce(load(v),u,p),y=load(v+h),z=times(y,w,p);
   save(v,add(x,y));save(v+h,sub(x,y));save(v+2*h,add(x,z));save(v+3*h,sub(x,z));}
 }else if(skip)copy(s.v,t.v,h);else vec(i,h){
   V a=load(t.v+i),b=load(s.v+i);save(t.v+i,reduce(add(a,b),u,p));save(s.v+i,reduce(sub(a,b),u,p));}
 pair(four?half:ntt,&t,&s,nt);}
FI V dotv(V*a,V*b,Z k,V p,V inv,V u){
#ifdef ARMV
 int64x2_t l=vmull_s32(vget_low_s32(a[0]),vget_low_s32(b[0]));int64x2_t h=vmull_high_s32(a[0],b[0]);
 for(Z j=1;j<k;j++){l=vmlal_s32(l,vget_low_s32(a[j]),vget_low_s32(b[-(int)j]));h=vmlal_high_s32(h,a[j],b[-(int)j]);}
 V v=vuzp1q_s32(vreinterpretq_s32_s64(l),vreinterpretq_s32_s64(h));V c=vreinterpretq_s32_u32(vmulq_u32(raw(v),raw(inv)));
 l=vmlsl_s32(l,vget_low_s32(c),vget_low_s32(p));h=vmlsl_high_s32(h,c,p);
 return reduce(vuzp2q_s32(vreinterpretq_s32_s64(l),vreinterpretq_s32_s64(h)),u,p);
#elif defined(X86V)
 V l=splat(0),h=splat(0);
 each(j,k){V x=a[j],y=b[-(int)j];l=_mm256_add_epi64(l,_mm256_mul_epi32(x,y));h=_mm256_add_epi64(h,_mm256_mul_epi32(odd(x),odd(y)));}
 V c=mullo(_mm256_blend_epi32(l,_mm256_slli_epi64(h,32),0xaa),inv);
 return reduce(sub(_mm256_blend_epi32(odd(l),h,0xaa),high(c,p,0)),u,p);
#else
 i64 v=0;each(j,k)v+=(i64)a[j]*b[-(int)j];return reduce((v-(i64)(i32)((u32)v*(u32)inv)*p)>>32,u,p);
#endif
}
typedef struct{i32*z,*a,*b;Mod m;Z k,lo,hi,len;int sum;}Dot;
FI void column(const Dot*d,Z k,Z i,V q){
 Mod m=d->m;Z len=d->len;V p=splat(m.p),u=splat(m.unit),inv=splat(m.inv);Wt w=decode(q,p);V a[LANES],b[2*LANES];
 each(r,k){a[r]=load(d->a+r*len+i);b[k+r]=load(d->b+r*len+i);if(k>5&&(k!=7||r>=4))b[k+r]=reduce(b[k+r],u,p);b[r]=times(b[k+r],w,p);}
 each(r,k){V v=dotv(a,b+k+r,k,p,inv,u);if(d->sum)v=add(v,load(d->z+r*len+i));save(d->z+r*len+i,v);}}
FI void columns(const Dot*d,Z k){
#if defined(ARMV)||defined(X86V)
 for(Z i=d->lo;i<d->hi;i+=4*WIDTH){Roots q=unzip(d->m.tw+i/2);column(d,k,i,q.even);column(d,k,i+WIDTH,sub(splat(0),q.even));
  column(d,k,i+2*WIDTH,q.odd);column(d,k,i+3*WIDTH,sub(splat(0),q.odd));}
#else
 for(Z i=d->lo;i<d->hi;i++){i32 w=d->m.tw[i/2];column(d,k,i,i&1?-w:w);}
#endif
}
F void dot(void*ptr,int nt){Dot d=*(Dot*)ptr;Z l=d.lo,h=d.hi,k=d.k;
 if(nt>1&&(h-l)*k>=65536){Dot f=d;d.hi=f.lo=l+((h-l)/(4*WIDTH)*(nt-nt/2)/nt)*(4*WIDTH);pair(dot,&d,&f,nt);return;}
 if(k==1){V p=splat(d.m.p),inv=splat(d.m.inv);
  for(Z i=l;i<h;i+=WIDTH){V v=point(load(d.a+i),load(d.b+i),inv,p);if(d.sum)v=add(v,load(d.z+i));save(d.z+i,v);}
 }else specialize(k,columns,&d);}
F void dots(i32*z,i32*a,i32*b,Z n,Mod m,int sum,int nt){Z len=span(n);Dot d={z,a,b,m,n/len,0,len,pitch(len),sum};dot(&d,nt);}
typedef struct{i32*z;Big x;Conv*c;}Op;
F void forward(void*ptr,int nt){
 Op*a=ptr;Z n=a->c->n,h=span(n);int skip=a->x.n<=n/2&&h>MINSPAN;Z fill=skip?h/2:h;if(n!=h)scatter(a->z,a->x,n/h,h,fill);
 else{copy(a->z,a->x.d,a->x.n);clear(a->z+a->x.n,fill-a->x.n);}NTT t={a->z,n,h,a->c->m,-skip};lanes(&t,nt);}
F void conv(void*ptr,int nt){
 Conv*c=ptr;Z n=c->n;Mod m=c->m;i32*x=(i32*)c->z,*y=c->tmp;Op a={x,c->a,c},b={y,c->b,c};NTT f={x,n,span(n),m,1};
 if(same(c->a,c->b))y=x;
 if(!c->b.d||x==y)forward(&a,nt);
 else pair(forward,&a,&b,nt);
 dots(x,x,y,n,m,0,nt);if(c->x){
  i32*z=c->x->q.n?x+slotsz(n):y+slotsz(n);a=(Op){z,c->x->t,c};b=(Op){y,c->y->q,c};pair(forward,&a,&b,nt);dots(x,z,y,n,m,1,nt);
  if(c->x->q.n){a.x=c->x->q;forward(&a,nt);dots(z,z,y,n,m,0,nt);NTT g=f;g.v=z;pair(lanes,&f,&g,nt);return;}}
 lanes(&f,nt);}
F void convs(void*arg,int nt){Conv*c=arg;if(c->m.p==P)conv(c,nt);else if(c->tmp&&c->tmp==c[1].tmp){conv(c,nt);conv(c+1,nt);}
 else pair(conv,c,c+1,nt);}
typedef struct{u32*z,*buf;Z start,end,n,stride;i64 out;int twice;}Chunk;
#if defined(ARMV)&&defined(__SIZEOF_INT128__)
typedef struct{int64x2_t lo,hi;}Wide;
FI Wide madd(Wide sum,V x,V y,V z,i32 a,i32 b,i32 c){
 sum.lo=vmlal_n_s32(sum.lo,vget_low_s32(x),a);sum.hi=vmlal_high_n_s32(sum.hi,x,a);
 sum.lo=vmlal_n_s32(sum.lo,vget_low_s32(y),b);sum.hi=vmlal_high_n_s32(sum.hi,y,b);
 sum.lo=vmlal_n_s32(sum.lo,vget_low_s32(z),c);sum.hi=vmlal_high_n_s32(sum.hi,z,c);return sum;}
#endif
FI u32 decimal(u32*z,u64 v,u32 cy){v=(v&INT64_MAX)+cy;
#ifdef __SIZEOF_INT128__
 const __uint128_t inv=(((__uint128_t)1<<93)+B-1)/B;u32 q=(v*inv)>>93;
#else
 u32 q=v/B;
#endif
 *z=(u32)v-q*B;return q;}
F void carries(void*ptr,int nt){
 Chunk*chunk=ptr;u32*z=chunk->z,*buf=chunk->buf;Z start=chunk->start,len=chunk->end,n=chunk->n,stride=chunk->stride;
 if(nt>1&&len-start>=32768){
  Chunk l=*chunk,r=*chunk;l.end=r.start=start+(u64)(len-start)*(nt-nt/2)/nt;pair(carries,&l,&r,nt);i64 cy=l.out;
  for(Z i=r.start;i<len&&cy;i++){u64 v=cy+z[i]+(i64)B*B;z[i]=v%B;cy=(i64)(v/B)-B;}chunk->out=r.out+cy;return;}
 const i64 a=(i64)Q*R,b=(i64)P*R,c=(i64)P*Q;i64 cy=0,bias=n>2*SPAN?1LL<<38:1LL<<34;
 Z h=span(n),k=n/h,step=pitch(h),r=start%k,pos=start/k;i64 scale=chunk->twice?2:1,al=scale*(a%B),bl=scale*(b%B),cl=scale*(c%B);
 i64 ah=scale*(a/B),bh=scale*(b/B),ch=scale*(c/B);u32 extra=0;pos=pos?h-pos:0;
 for(Z i=start;i<len;){
#if defined(ARMV)&&defined(__SIZEOF_INT128__)
  while(!r&&pos>=4&&len-i>=4*k){i64 t[LANES*4];const Wide zero={vdupq_n_s64(0),vdupq_n_s64(0)};
   const Wide round={vdupq_n_s64(bias),vdupq_n_s64(bias)};Wide prev=zero;
   each(col,k){const i32*p=(const i32*)buf+col*step+pos-3;V u=load(p),v=load(p+stride),w=load(p+2*stride);
    Wide q=madd(round,u,v,w,3277,1456,1170);V d=vcombine_s32(vmovn_s64(vshrq_n_s64(q.lo,39)),vmovn_s64(vshrq_n_s64(q.hi,39)));
    u=vmlsq_n_s32(u,d,P);Wide x=madd(prev,u,v,w,al,bl,cl);vst1q_s64(t+4*col,x.lo);
    vst1q_s64(t+4*col+2,x.hi);prev=madd(zero,u,v,w,ah,bh,ch);}
   t[3]+=cy+B;t[2]+=vgetq_lane_s64(prev.hi,1);t[1]+=vgetq_lane_s64(prev.hi,0);
   t[0]+=vgetq_lane_s64(prev.lo,1);cy=vgetq_lane_s64(prev.lo,0)-B;
   for(Z row=4;row--;)for(Z col=0;col<k;col++,i++){u64 v=t[4*col+row]+z[i]+(i64)B*B-B;extra=decimal(z+i,v,extra);}
   pos-=4;}
  if(i==len)break;
#endif
  Z cnt=minz(len-i,k-r),j=pos+r*step;if(k==1&&pos){cnt=len-i;step=(Z)-1;}r=0;pos=(pos-1)&(h-1);
  for(Z col=0;col<cnt;col++,j+=step,i++){
   i64 u=(i32)buf[j],v=(i32)buf[stride+j],w=(i32)buf[2*stride+j];u-=((3277*u+1456*v+1170*w+bias)>>39)*P;
   u64 t=u*al+v*bl+w*cl+cy+z[i]+(i64)B*B;extra=decimal(z+i,t,extra);cy=u*ah+v*bh+w*ch-B;}}
 chunk->out=cy+extra;}
F void crt(u32*z,Z len,Z n,u32*buf,Z stride,Z start,int nt,int twice){
 int wrap=len>n;len=minz(len,n);Chunk c={z,buf,start,len,n,stride,0,twice};carries(&c,nt);if(start)return;i64 cy=c.out;
 for(Z i=len;cy;i++){if(wrap&&i==n)i=0;u64 v=cy+z[i]+(i64)B*B;z[i]=v%B;cy=(i64)(v/B)-B;}}
F Z padded(Z len){if(len>8*extent)return(len+extent-1)/extent*extent;Z n=MINSPAN;while(n<len)n*=2;return n;}
F Z quantum(Z n){return n<=128?64:n<=256?128:minz(padded(n)/8,extent);}
F Z smooth(Z n){Z u=quantum(n);return(n+u-1)/u*u;}
F Z smaller(Z n){Z u=quantum(n);return maxz(1,n/u)*u;}
typedef struct{Sum*x,*y,*out;Z start;int twice,*reuse;}Batch;
F int compute(u32*z,Big a,Big b,int nt,Z n,Batch batch){
 Sum*x=batch.x,*s=batch.out;int*reuse=batch.reuse;Z start=batch.start;int slots=reuse||(!x&&start)||!b.d||nt>=3?3:nt;
 if(same(a,b))slots=0;
 Z size=slotsz(n),stride=s?2*size:size,work=x&&!s?2*size:size;u32*buf=tmpbuf();while(slots>1&&3*stride+work*slots>avail(nt))slots--;
 if(n>plan||3*stride+work*slots>avail(nt))arith();
 Conv c[3];
 for(int i=0;i<3;i++){int slot=!slots?0:!i?slots-1:i==2&&slots==3;i32*tmp=slots?(i32*)(buf+3*stride+slot*work):NULL;
  c[i]=(Conv){a,b,n,buf+i*stride,mods[i],tmp,x,batch.y};}
 if(reuse){if(slots&&*reuse){if(*reuse>0){Conv t=c[slots-1];c[slots-1]=c[2];c[2]=t;}for(int i=0;i<slots;i++)c[i].b.d=NULL;}
  *reuse=!slots?0:*reuse>0?-1:1;}
 if(n<8192)nt=1;
 if(slots==1)each(i,3)conv(c+i,nt);
 else fork2(convs,c+1,c,nt,nt-(nt+1)/3);
 if(s){
  clear(s->t.d,s->t.n);clear(s->q.d,s->q.n);crt(s->t.d,s->t.n-2,n,buf,stride,0,nt,0);crt(s->q.d,s->q.n-1,n,buf+size,stride,0,nt,0);
 }else{Z len=start?a.n+1:a.n+b.n-1;if(x||(start&&z==a.d))clear(z+start,len+2-start);crt(z,len,n,buf,stride,start,nt,batch.twice);}
 return slots==3;}
F void accum(u32*restrict z,u64*restrict t,const u32*restrict a,Z na,const u32*restrict b,Z nb,int high){
 for(Z block=0;block<nb;block+=16){Z end=minz(nb,block+16),j=block;
  for(;j+4<=end;j+=4){u64 w=b[j],x=b[j+1],y=b[j+2],v=b[j+3],*p=t+j;p[0]+=a[0]*w;p[1]+=a[1]*w+a[0]*x;p[2]+=a[2]*w+a[1]*x+a[0]*y;
   for(Z i=3;i<na;i++)p[i]+=a[i]*w+a[i-1]*x+a[i-2]*y+a[i-3]*v;
   p[na]+=a[na-1]*x+a[na-2]*y+a[na-3]*v;p[na+1]+=a[na-1]*y+a[na-2]*v;p[na+2]+=a[na-1]*v;}
  for(;j<end;j++)each(i,na)t[i+j]+=(u64)a[i]*b[j];
  if(high)for(Z i=block;i<end+na;i++){z[i]+=t[i]>>48;t[i]&=0xffffffffffffULL;}}
}
F void school(u32*restrict z,Z n,const u32*a,Z na,const u32*b,Z nb,Big x,Big y){
 u64 t[5*CUT+1];int high=nb+y.n>18;memset(t,0,n*8);if(high)clear(z,n);accum(z,t,a,na,b,nb,high);
 if(y.n)accum(z,t,x.d,x.n,y.d,y.n,high);
 u64 c=0;each(i,n){u64 hi=high?z[i]:0,v=t[i]+c+((1ULL<<48)%B)*hi;c=((1ULL<<48)/B)*hi+v/B;z[i]=v%B;}}
F const u64 normmax=6857654096078438ULL;
F u64 energy(const u32*a,Z n){u64 total=0;each(i,n){u32 d=a[i]<B/2?a[i]:B-a[i];d=(d>>16)+1;total+=(u64)d*d;}return total+233000000;}
F u64 norm(Big x){return energy(x.d,x.n);}
F void mul(u32*,const u32*,Z,const u32*,Z,int);
F int negate(u32*v,const u32*x,Z n,int cy){each(i,n){u32 t=B-1-x[i]+cy;cy=t>=B;v[i]=t-cy*B;}return cy;}
F int diff(u32*z,const u32*x,Z n,Z m){
 int borrow=0;each(i,m){int t=(int)x[i]-(i+m<n?(int)x[i+m]:0)-borrow;borrow=t<0;z[i]=t+borrow*B;}if(borrow)negate(z,z,m,1);
 return borrow;}
F u32 addlo(u32*z,const u32*x,Z n){u32 c=0;each(i,n){u32 t=x[i]+z[i]+c;c=t>=B;z[i]=t-c*B;}return c;}
F u64 scale(u32*x,Z n,u64 k,u64 cy){each(i,n){if(k==1&&!cy)break;u64 v=x[i];cy+=v*(k%B);x[i]=cy%B;cy=cy/B+v*(k/B);}return cy;}
F u32 addblk(u32*z,Z n,u32*x,Z k,int twice){u32 c=addlo(z,x,k);if(twice)c+=addlo(z,x,k);return c?scale(z+k,n-k,1,c):0;}
F void muladd(u32*z,Z n,Big a,Big b,u32*tmp,Z step,int nt){
 int square=same(a,b);Z width=step?step:square?CUT:4*CUT;if(!step){if(z==a.d)nofit();step=CUT;}if(z==a.d)clear(z+a.n,n-a.n);
 for(Z i=(a.n-1)/width*width;;i-=width){Z u=minz(a.n-i,width),end=minz(square?i+u:b.n,n-i);Z h=smooth(2*step-1);int reuse=0;
  int cache=step>CUT&&u>CUT&&end>step&&h<=plan&&h<=14*SPAN&&4*slotsz(h)<=avail(nt);
  for(Z j=(end-1)/step*step;;j-=step){Z v=minz(end-j,step);
   if(cache&&v>CUT){clear(tmp,u+v);compute(tmp,(Big){b.d+j,v},(Big){a.d+i,u},nt,h,(Batch){.reuse=&reuse});
   }else mul(tmp,a.d+i,u,b.d+j,v,nt);
   if(!j&&z==a.d)clear(z+i,u);
   Z k=i+j;addblk(z+k,n-k,tmp,minz(u+v,n-k),square&&i!=j);if(!j)break;}
  if(!i)break;}
}
F Z kspace(Z na,Z nb){Z m=(na+1)/2;return nb<=m+m/3?nb:m;}
F void kara(u32*z,const u32*a,Z na,const u32*b,Z nb,int nt){Z m=(na+1)/2;u32*w=tmpbuf();
 if(kspace(na,nb)==nb){mul(z,a,nb,b,nb,nt);base->used+=nb;
  for(Z i=nb;i<na;i+=nb){Z k=minz(na-i,nb);copy(w,z+i,nb);mul(z+i,a+i,k,b,nb,nt);scale(z+i+nb,k,1,addlo(z+i,w,nb));}
  base->used-=nb;return;}
 int x=diff(z,a,na,m),sq=a==b&&na==nb;int sign=x==(sq?x:diff(w,b,nb,m))?-1:1;base->used+=m;mul(z+m,z,m,sq?z:w,m,nt);copy(w,z+m,m);
 mul(z,a,m,b,m,nt);each(i,m){u32 t=z[m+i]+B;z[m+i]=t+sign*w[i];w[i]=t+sign*z[2*m+i];}mul(z+2*m,a+m,na-m,b+m,nb-m,nt);base->used-=m;
 int c=0;each(i,2*m){
  i64 t=(i64)z[i<m?i:i+m]+(i<m?z[m+i]:w[i-m])-B+c;if(i+2*m<na+nb)t+=z[i+2*m];c=(t>=B)+(t>=2*B)+(t>=3LL*B)-(t<0);z[m+i]=t-(i64)c*B;}
 scale(z+3*m,na+nb-3*m,1,c);}
#if defined(__SIZEOF_INT128__)&&SIZE_MAX>UINT32_MAX
typedef __uint128_t u128;
#define MOD64(k) (((u64)(k)<<46)+1)
typedef struct{u64 p,inv,one,root,scale,*tw;}Field;
FI u64 mul64(u64 x,u64 y,Field f){return((u128)x*y>>64)+f.p-((u128)(x*(y*f.inv))*f.p>>64);}
FI u64 fold(u64 x,u64 p){return x>=p?x-p:x;}
F u64 pow64(u64 x,u64 n,Field f){u64 d=f.one;for(;n;n>>=1,x=mul64(x,x,f))if(n&1)d=mul64(d,x,f);return d;}
FI void stripe(u64*v,Z n,Z step,Z width,Field f,int back,u64 t){
 u64 seed[47],p=f.p;int d=0;for(Z h=1;h<n;h*=2){seed[d++]=t;t=mul64(t,t,f);}
 for(int j=0;j<d;j+=2){int four=j+1<d,l=back?j:d-j-1-four;Z h=(Z)1<<l,cnt=n/((2<<four)*h),m=h*step;
  each(k,cnt){Z r=back?cnt-1-k:k;u64 w=mul64(seed[l+four],f.tw[r],f);u64 g=four?mul64(seed[l],f.tw[2*r+back],f):w;
   u64 b=four?mul64(seed[l],f.tw[2*r+!back],f):0;u64*a=v+(2<<four)*k*m;
   for(Z o=0;o<(step==1?1:h);o++,a+=step)each(i,step==1?h:width){
     u64*z=a+i,x=z[0],y=z[m];if(back){u64 u=x+y,q=mul64(y+8*p-x,g,f);
      if(four){u64 s=z[2*m]+z[3*m],e=mul64(z[3*m]+8*p-z[2*m],b,f);z[2*m]=mul64(s+16*p-u,w,f);z[3*m]=mul64(e+2*p-q,w,f);
       u=fold(u+s,16*p);q+=e;}
      z[0]=fold(u,8*p);z[m]=q;
     }else{x=fold(x,4*p);
      if(four){u64 u=mul64(z[2*m],w,f),q=mul64(z[3*m],w,f);u64 e=mul64(y+q,g,f),s=mul64(y+2*p-q,b,f);z[0]=x+u+e;z[m]=x+u+2*p-e;
       z[2*m]=x+2*p-u+s;z[3*m]=x+4*p-u-s;
      }else{y=mul64(y,w,f);z[0]=x+y;z[m]=x+2*p-y;}}}
  }}
}
typedef struct{u64*x,*y;const u32*a,*b;Z na,nb,r,c,width,lo,hi,odd;Field f;int stage;u32*z,*high;u128 cy;}Mat;
FI void oddfft(u64*v,Z h,Z c,Z w,Field f,const u64*t,Z s){u64 p=f.p;Z m=h*c;
 each(i,h)each(d,w){u64*x=v+i*c+d,y[7];y[0]=0;each(k,s)y[0]+=x[k*m];y[0]=fold(fold(fold(y[0],32*p),16*p),8*p);
  for(Z j=1;j<s;j++){u128 a=0;for(Z k=1;k<s;k++)a+=(u128)x[k*m]*t[j*k%s];y[j]=fold(*x+(a>>64)+p-((u128)((u64)a*f.inv)*p>>64),8*p);}
  each(j,s)x[j*m]=y[j];}
}
FI void tall(u64*v,Z r,Z c,Z w,Field f,int back,Z s){
 Z h=r/s,m=h*c;u64 t=back||s>1?pow64(f.root,c,f):f.one;if(s==1){stripe(v,r,c,w,f,back,t);return;}
 u64 powers[7]={f.one,pow64(t,h*(back?s-1:1),f)};for(Z j=2;j<s;j++)powers[j]=mul64(powers[j-1],powers[1],f);
 if(back)each(j,s)stripe(v+j*m,h,c,w,f,1,pow64(t,s-j,f));
 if(s==3)oddfft(v,h,c,w,f,powers,3);
 else if(s==5)oddfft(v,h,c,w,f,powers,5);
 else oddfft(v,h,c,w,f,powers,7);
 if(!back)each(j,s)stripe(v+j*m,h,c,w,f,0,pow64(t,j,f));}
F void rect(void*ptr,int nt){Mat m=*(Mat*)ptr;Z l=m.lo,h=m.hi,r=m.r,c=m.c,w=m.width;Field f=m.f;
 if(nt>1&&h-l>1){Mat b=m;m.hi=b.lo=l+(h-l)*(nt-nt/2)/nt;pair(rect,&m,&b,nt);
  if(m.stage==4){for(Z i=m.hi;i<h&&m.cy;i++){m.cy+=m.z[i];m.z[i]=m.cy%B;m.cy/=B;}((Mat*)ptr)->cy=m.cy+b.cy;}return;}
 if(m.stage>=3){u64 inv=6*f.one%f.p;u128 cy=0;
  for(Z i=l;i<h;i++){u64 v=fold(mul64(m.x[i],f.scale,f),f.p);
   if(m.stage==3){m.z[i]=v;m.high[i]=v>>32;}else{
    u64 u=((u64)m.high[i]<<32)|m.z[i];cy+=u+(u128)MOD64(3150)*fold(mul64(v+f.p-u,inv,f),f.p);m.z[i]=cy%B;cy/=B;}}
  ((Mat*)ptr)->cy=cy;return;}
 Z s=m.odd;for(Z i=l;i<h;i++){
  if(m.stage==1){
   u64*x=m.x+i*c,*y=m.y+i*c;Z k=0;for(Z d=1;d<r/s;d*=2)k=k*2+!!(i&d);k=k*s+i/(r/s);u64 t=pow64(f.root,k,f);stripe(x,c,1,1,f,0,t);
   if(x!=y)stripe(y,c,1,1,f,0,t);
   each(j,c)x[j]=mul64(x[j],y[j],f);
   stripe(x,c,1,1,f,1,pow64(f.root,r-k,f));
  }else{Z j=i*w;
   if(m.stage==0){
    for(Z k=j;k<r*c;k+=c)for(Z d=k;d<k+w;d++){m.x[d]=d<m.na?m.a[d]:0;if(m.x!=m.y)m.y[d]=d<m.nb?m.b[d]:0;}
    if(m.x!=m.y)tall(m.y+j,r,c,w,f,0,s);}
   tall(m.x+j,r,c,w,f,m.stage==2,s);}}
}
F Z wide(u32*z,const u32*a,Z na,const u32*b,Z nb,int nt,Z wrap){Z len=na+nb-1,goal=wrap?wrap:len,n=SIZE_MAX,odd=1;
 for(Z s=1;s<=7;s+=2){if(goal>(s<<47))continue;Z h=s;while(h<goal)h*=2;if(h<n){n=h;odd=s;}}if(n==SIZE_MAX||(wrap&&n>=len))return 0;
 if(wrap)len=n;
 Z w=512,r=odd;while(w>1&&w*maxz(odd*odd,nt*nt)>n)w/=2;while(4*r*r*w<=n)r*=2;Z c=n/r;int sq=a==b&&na==nb;
 Z need=(sq?2:4)*n+c+len,words=avail(nt);if(need+1>words)return 0;u32*v=tmpbuf();Z pad=(-(uintptr_t)v/4)&(2*w-1);
 u64*x=(u64*)(v+(need+pad<=words?pad:pad&1)),*y=sq?x:x+n;
 Mat m={.x=x,.y=y,.a=a,.b=b,.na=na,.nb=nb,.r=r,.c=c,.width=w,.odd=odd,.z=z,.high=(u32*)(y+n)+c};
 for(int j=0;j<2;j++){u64 p=MOD64(j?3780:3150),one=-p%p;Field f={p,2-p,one,0,(u128)one*one%p,y+n};f.root=pow64(29*one%p,(p-1)/n,f);
  f.scale=(f.scale+(u128)((n-f.scale%n)%n)*p)/n;if(c>1)f.tw[0]=one;
  for(Z h=1;h<c/2;h*=2){u64 step=pow64(f.root,n/(4*h),f);each(k,h)f.tw[h+k]=mul64(f.tw[k],step,f);}m.f=f;
  for(m.stage=0;m.stage<3;m.stage++){m.hi=m.stage==1?r:c/w;rect(&m,nt);}m.stage+=j;m.hi=len;rect(&m,nt);}
 if(wrap){for(Z i=0;m.cy;i=i+1==n?0:i+1){m.cy+=z[i];z[i]=m.cy%B;m.cy/=B;}}else if(m.cy>=B)arith();
 else z[len]=m.cy;
 return n;}
#else
#define wide(...) 0
#endif
F void mul(u32*z,const u32*a,Z na,const u32*b,Z nb,int nt){for(;na&&!*a;a++,na--)*z++=0;
 for(;nb&&!*b;b++,nb--)*z++=0;
 if(na<nb){mul(z,b,nb,a,na,nt);return;}
 if(nb<=3){if(!nb){clear(z,na);return;}u64 x=b[0],y=nb>1?b[1]:0,v=nb>2?b[2]:0,c=0,prev=0,older=0;
  each(i,na+nb-1){u64 d=i<na?a[i]:0;c+=x*d+y*prev+v*older;z[i]=c%B;c/=B;older=prev;prev=d;}z[na+nb-1]=c;return;}
 if(nb<=18&&na>4*CUT){
  u64 cy=0;each(i,na+nb){Z lo=i<na?0:i-na+1,hi=minz(i+1,nb);for(Z j=lo;j<hi;j++)cy+=(u64)a[i-j]*b[j];z[i]=cy%B;cy/=B;}return;}
 if(nb<=CUT&&na<=4*CUT){school(z,na+nb,a,na,b,nb,(Big){0},(Big){0});return;}if(nt>1&&na+nb<16384&&6*padded(na+nb-1)<=avail(1))nt=1;
 Z lim=plan,words=avail(nt);if(na+nb>64*SPAN&&nb>8*SPAN&&wide(z,a,na,b,nb,nt,0))return;
 int small=WIDTH==1&&nb<=4*CUT&&words>=na+1+SLICE;
 if(lim>14*SPAN&&na+nb>14*SPAN+1&&(na+nb>lim+1||energy(a,na)+energy(b,nb)>normmax))lim=14*SPAN;
 Z len=smooth(na+nb-1);if(small||(len>lim&&nb>lim/2&&words>=4*slotsz(lim)+kspace(na,nb))){kara(z,a,na,b,nb,nt);return;}
 clear(z,na+nb);Big left={(u32*)a,na},right={(u32*)b,nb};int square=a==b&&na==nb;
 if(len<=lim&&(square?3:4)*slotsz(len)<=words){compute(z,left,right,nt,len,(Batch){0});return;}
 if(lim&&nb>lim&&words>=4*slotsz(lim)+8*lim){
  Z tile=2*lim;while(tile<=(words-4*slotsz(lim))/8)tile*=2;u32*w=tmpbuf();base->used+=2*tile;muladd(z,na+nb,left,right,w,tile,nt);
  base->used-=2*tile;return;}
 if(4*slotsz(lim)>words){lim=smaller(words/4);if(4*slotsz(lim)>words)lim=smaller(lim-1);}
 if(lim<=(WIDTH==1?2048:512)){u32 w[5*CUT];muladd(z,na+nb,left,right,w,0,1);return;}
 Z step=na+nb<=lim+1?lim:lim/2,x=nb<=step?lim-nb+1:step;for(Z j=0;j<nb;j+=step){Z m=minz(nb-j,step),prev=0;int reuse=0;
  for(Z i=square?j:0;i<na;i+=x){
   Z k=minz(na-i,x),n=smooth(k+m-1);if(reuse&&n*3>=prev*2)n=prev;if(n!=prev)reuse=0;Big u={(u32*)a+i,k},v={(u32*)b+j,m};
   compute(z+i+j,u,v,nt,n,(Batch){.twice=square&&i!=j,.reuse=&reuse});prev=n;}}
}
F Big number(u32*d,u64 k){Z n=0;do d[n++]=k%B;while((k/=B));return(Big){d,n};}
FI Big term(u32*d,u64 a,u64 b){
 u64 u=a%B,v=b%B,x=a/B,y=b/B;u64 l=u*v,m=x*v+y*u+l/B,h=x*y+m/B;d[0]=l%B;d[1]=m%B;d[2]=h%B;if(h>=B)d[3]=h/B;
 return(Big){d,h>=B?4:h?3:d[1]?2:1};}
F void trim(Big*x){while(x->n>1&&!x->d[x->n-1])--x->n;}
F Big prod(Big a,Big b,u32*buf,int nt){Big z={buf,a.n+b.n};mul(z.d,a.d,a.n,b.d,b.n,nt);trim(&z);return z;}
F Big linear(Big x,u64 k,u64 c){c=scale(x.d,x.n,k,c);for(;c;c/=B)x.d[x.n++]=c%B;return x;}
F void merge(Big*x,Big y,int sign){int cy=0;
 for(Z i=0;i<y.n||cy;i++){if(i==x->n&&sign<0)arith();if(i==x->n)x->d[x->n++]=0;
  int s=(int)x->d[i]+cy+(i<y.n?sign*(int)y.d[i]:0);cy=(s>=B)-(s<0);x->d[i]=s-cy*B;}
 trim(x);}
F void shorten(Big*x,Z cut){if(x->n<=cut)*x=number(x->d,0);else*x=(Big){x->d+cut,x->n-cut};}
F int merged(Sum*s,Sum*x,Sum*y,int nt){
 Z a=x->p.n+y->t.n,b=x->t.n+y->q.n,c=x->q.n+y->q.n;Z n=smooth(maxz(a,maxz(b,c))-1);if(nt>1&&n<16384&&9*n<=avail(1))nt=1;
 if(x->p.n<=(WIDTH==1?2*CUT:CUT)||a-1<=n/2||n>plan||7*slotsz(n)>avail(nt))return 0;
 if(n>7*SPAN){u64 e=norm(y->q);if(e+norm(x->p)+norm(y->t)+norm(x->t)>normmax||(n>14*SPAN&&e+norm(x->q)>normmax))return 0;}
 s->t.n=maxz(a,b)+1;s->q.n=c;compute(NULL,x->p,y->t,nt,n,(Batch){.x=x,.y=y,.out=s});trim(&s->t);trim(&s->q);return 1;}
F Z twid;F int ramanujan,compact;
typedef struct{unsigned d,p;u64 max;}Power;
F Power powers[PRIMES];F int npow;
F void prime_powers(void){unsigned primes[PRIMES]={0};npow=0;
 for(unsigned p=ramanujan?5:7;p<PRIMES;++p){unsigned k;for(k=2;k*k<=p&&p%k;k++){}
  if(k*k>p&&(ramanujan?p!=11:p!=23&&p!=29))for(k=p;k<PRIMES;k*=p)primes[k]=p;}
 each(d,PRIMES)if(primes[d])powers[npow++]=(Power){d,primes[d],UINT64_MAX/B/primes[d]};}
FI void div1(u32*v,u64*cy,u64 d){u64 t=*cy*B+*v;*v=t/d;*cy=t%d;}
F void divpair(Big*x,Big*y,u64 d){
 u64 a=0,b=0;Z i=x->n,j=y->n;while(i||j){if(i)div1(x->d+--i,&a,d);if(j)div1(y->d+--j,&b,d);}if(a||b)arith();trim(x);trim(y);}
F void cancel(Sum*x,Sum*y){u64 g=1;Z m=x->b,nl=m-x->a,nr=y->b-m;unsigned step=ramanujan?4:6;
 for(int i=0;i<npow;i++){Power a=powers[i];unsigned d=a.d;if(d>=step*(nl+nr))break;unsigned t=d-m%d;if(t>nr)continue;
  unsigned h=d/step;int k=(h-t<nl)+(d/2-t<nl)+(d-1-h-t<nl);while(k-->0){if(g>a.max){divpair(&x->p,&y->q,g);g=1;}g*=a.p;}}
 if(g!=1)divpair(&x->p,&y->q,g);}
F Z scaled(Z n,u64 p,u64 q){return n/q*p+n%q*p/q;}
F Z prec(Z n){return ramanujan?scaled(n,887,1000)+8:scaled(n,1576,1000)+6;}
F int shortsum(Big*z,Big a,Big b,Big c,Big d){
 if(a.n<b.n){Big tmp=a;a=b;b=tmp;}if(c.n<d.n){Big tmp=c;c=d;d=tmp;}if(b.n>CUT||d.n>CUT||a.n>4*CUT||c.n>4*CUT)return 0;
 z->n=1+maxz(a.n+b.n,c.n+d.n);school(z->d,z->n,a.d,a.n,b.d,b.n,c,d);trim(z);return 1;}
F void clip(Sum*s){Z a=s->a,b=s->b,n=b-a,keep=prec(s->end-a);
 if(n>=BLOCK&&s->q.n>keep){Z cut=s->q.n-keep;shorten(&s->q,cut);shorten(&s->t,cut);if(b<s->end)shorten(&s->p,cut);}}
F void join(Sum*s,Sum*x,Sum*y,u32*pd,u32*qd,u32*td,int nt){
 Z a=s->a,b=s->b,n=b-a;if(n<=BLOCK)cancel(x,y);if(b<s->end)s->p=prod(x->p,y->p,pd,nt);s->t.d=td;s->q.d=qd;
 if(n<BLOCK||!merged(s,x,y,nt)){
  if(n<4||!shortsum(&s->t,x->t,y->q,x->p,y->t)){
   s->t=prod(x->t,y->q,td,nt);Big t=prod(x->p,y->t,qd,nt);merge(&s->t,t,!ramanujan&&n==2?-1:1);}
  u32*end=qd+x->q.n+y->q.n;if(y->q.d>=qd&&y->q.d<end)y->q.d=move(end,y->q.d,y->q.n);s->q=prod(x->q,y->q,qd,nt);}
 clip(s);}
F double rate(Z n,Z last){Z b=1,l=0;for(;b<=last/2;b*=2)l++;double d=(double)(last-b)/b,x=n;while(x>64)x*=0.5;
 return(ramanujan?0.801:1.561212)+0.10034333*(l+d*(1.44-0.44*d))-0.00247*x;}
F Z midpoint(Z a,Z b,int tail){Z n=b-a;
 if(!ramanujan&&tail&&n>=4096){Z k=n/7*2,keep=prec(n),h=MINSPAN;double w=rate(k,a+k)-1.576;while(h<keep+w*n*.22)h*=2;
  Z goal=3*h/4<keep+w*n*.22?h:3*h/4;Z fit=(goal-keep)/(w+.03);if(fit*5>=n&&fit*3<=n)return a+fit/2*2;}
 return a+(tail&&n>=1024?n/7*2:n==2?1:(n+1)/4*2);}
F Z pivot(Z a,Z b,Z end,int nt){Z n=b-a,mid=midpoint(a,b,b==end&&nt==1);if(n<256||b==end)return mid;double w=rate(n,b),q=n*w;
 if(q*.96>(ramanujan?.887:1.576)*(end-a))return mid;
 Z r=padded(q/2+1);double h=(q>1.5*r?0.75:0.5)*r-3;if(h<0.39*q||h>0.49*q)return mid;Z k=h/w;
 for(int i=0;i<2;i++){w=rate(k,a+k);k=h/(w+0.01);}return k*3>=n&&k*2<n?a+k/2*2:mid;}
FI u64 cancel_leaf(u64*x,u64 p,int k){u64 d=1;while(k--&&*x%p==0){*x/=p;d*=p;}return d;}
FI u64 peel(u64*x,u64*y,u64*z,u64 p,int k){return cancel_leaf(*x%p==0?x:*y%p==0?y:z,p,k);}
F void split(void*data,int nt){Sum*s=data;Z a=s->a,b=s->b,n=b-a,row=3*twid+5;u32*pd=s->data,*qd=pd+twid*n,*td=qd+(twid+2)*n;
 if(n==1){
  u64 k=b,x=(ramanujan?4:6)*(k-1)+1,y=2*k-1,z=x+(ramanujan?2:4);u64 l0=ramanujan?1103:13591409,l1=ramanujan?26390:545140134,c;
  if(ramanujan){u64 g=peel(&x,&y,&z,3,8);g*=peel(&x,&y,&z,11,4);c=3073907232ULL/g;}else{
   u64 g=cancel_leaf(&y,3,2);g*=peel(&x,&y,&z,5,3);g*=peel(&x,&y,&z,23,3);g*=peel(&x,&y,&z,29,3);c=10939058860032000ULL/g;}
  if(k<=600000){u64 v=x*y*z;s->p=number(pd,v);s->q=term(qd,c,k*k*k);s->t=term(td,v,l0+l1*k);return;}
  u32 u[3];s->p=linear(term(pd,x,y),z,0);s->q=linear(linear(term(qd,c,k),k,0),k,0);
  s->t=prod(s->p,linear(number(u,k),l1,l0),td,1);return;}
 Z m=pivot(a,b,s->end,nt),off=(m-a)*row;Sum x={.a=a,.b=m,.end=s->end,.data=s->temp,.temp=s->data};
 Sum y={.a=m,.b=b,.end=s->end,.data=s->temp+off,.temp=s->data+off};
 if(nt>1&&n>=512)fork2(split,&x,&y,nt,(int)((double)(m-a)*nt/n+.5));
 else{split(&x,1);split(&y,1);}join(s,&x,&y,pd,qd,td,nt);}
F Z live(Sum*s){return s->p.n+s->q.n+s->t.n;}
F void tail_join(Sum*s,Sum*x,Sum*y,Z off,Z q,Z td,Z size,int nt){u32*v=s->data;s->q.d=v;s->t.d=v+q;rebase(v+maxz(off,q+(size-td)));
 if(!merged(s,x,y,nt)){rebase(v+size);u32*t=v+td;Z len=x->t.n+y->q.n,cross=x->p.n+y->t.n,h=smooth(maxz(len,cross)-1);
  if(len>=cross&&x->p.n>CUT&&h<=plan&&h<=7*SPAN&&5*slotsz(h)<=avail(nt)){
   Sum l={.t=x->p},r={.q=y->t};compute(t,x->t,y->q,nt,h,(Batch){.x=&l,.y=&r});
  }else{mul(t,x->t.d,x->t.n,y->q.d,y->q.n,nt);clear(t+len,size-td-len);h=smooth(cross-1);
   if(x->p.n>CUT&&h<=plan&&h<=14*SPAN&&4*slotsz(h)<=avail(nt))compute(t,x->p,y->t,nt,h,(Batch){0});
   else muladd(t,size-td,x->p,y->t,x->t.d,x->t.n/2,nt);}
  s->t=(Big){t,size-td};trim(&s->t);x->q.d=move(t-x->q.n,x->q.d,x->q.n);s->q=prod(x->q,y->q,v+y->q.n,nt);}
 clip(s);}
F char state[sizeof scratch];F u64 hdr[6];
F u64 checksum(const u32*x,Z n){u64 h=0;each(i,5)h=(h^hdr[i])*0x9e3779b185ebca87ULL;
 each(i,n){if(x[i]>=B)fail("invalid checkpoint limb");h=(h^x[i])*0x9e3779b185ebca87ULL;}return h;}
F void ckname(Z end,int phase){int n=snprintf(state,sizeof state,"%s%spi-%zu-%d-%zu.bin",ckpt,sep(ckpt),end,phase,2*twid+compact);
 if(n<0||(Z)n+16>=sizeof state)fail("invalid checkpoint path");}
F void resume(Sum*s){ckname(s->end,ramanujan);FILE*f=fopen(state,"rb");if(!f&&errno!=ENOENT)fail("cannot open checkpoint");
 hdr[0]=0x504953554d000100ULL+ramanujan;hdr[1]=hdr[2]=s->end;if(!f)return;u64 tag=hdr[0],room=arena-s->data;
 if(fread(hdr,sizeof hdr,1,f)!=1||hdr[0]!=tag||hdr[1]!=s->end||hdr[2]>=s->end||hdr[2]%2||!hdr[3]||!hdr[4]||
   hdr[3]>=room/2||hdr[4]>room-2*hdr[3]-1||hdr[4]>hdr[3]+5)
  fail("invalid checkpoint");
 Z cnt=hdr[3]+hdr[4];
 if(fread(s->data,4,cnt,f)!=cnt||getc(f)!=EOF||ferror(f)||fclose(f)||
   checksum(s->data,cnt)!=hdr[5]||!s->data[hdr[3]-1]||!s->data[cnt-1])
  fail("invalid checkpoint");
}
F void save_sum(Sum*s){char tmp[sizeof state+24];snprintf(tmp,sizeof tmp,"%s.%lu.tmp",state,PID);FILE*f=fopen(tmp,"wbx");
 if(!f)fail("cannot create checkpoint");
 hdr[2]=s->a;hdr[3]=s->q.n;hdr[4]=s->t.n;Z cnt=hdr[3]+hdr[4];hdr[5]=checksum(s->data,cnt);
 int error=fwrite(hdr,sizeof hdr,1,f)!=1||fwrite(s->data,4,cnt,f)!=cnt||fflush(f)||sync_file(f);
 if(fclose(f)||error||replace_file(tmp,state)){remove(tmp);fail("cannot save checkpoint");}
}
F Z packed(Sum*s,int depth,int nt){
 Z a=s->a,b=s->b,n=b-a,peak=0;u32*v=s->data,*saved=v?arena:NULL;int tail=v&&ckpt&&b==s->end&&(!a||b>=1024);
 if(tail&&a==hdr[2]){s->q=(Big){v,hdr[3]};s->t=(Big){v+s->q.n,hdr[4]};s->temp=s->t.d+s->t.n;return live(s);}
 if(compact&&b==s->end&&n>=1024&&depth<4)depth=4;
 Z full=2*(3*twid+5)*n;if(!depth||(v&&full<=(Z)(arena-v)&&!(tail&&hdr[2]<b))){
  if(tail&&hdr[2]<b)fail("incompatible checkpoint");
  peak=full;if(v){if(peak>(Z)(saved-v))nofit();s->temp=v+peak/2;rebase(v+peak);split(s,nt);rebase(saved);}
 }else{Z m=midpoint(a,b,b==s->end);if(compact&&b==s->end&&n>=1024)m=a+n/(ramanujan?18*twid:maxz(18,6*twid))*2;
  Sum x={.a=a,.b=m,.end=s->end},y={.a=m,.b=b,.end=s->end};
  int reverse=b==s->end&&(a||n>=1024);Sum*first=reverse?&y:&x,*last=reverse?&x:&y;
  first->data=v;peak=packed(first,depth-1,nt);Z off=live(first);if(v&&off>(Z)(saved-v))nofit();
  last->data=v?v+off:NULL;peak=maxz(peak,off+packed(last,depth-1,nt));off+=live(last);
  Z p=b<s->end?x.p.n+y.p.n:0,t=x.p.n+y.t.n,q=maxz(x.q.n+y.q.n,t);Z qd=maxz(p,x.p.n+x.q.n);
  Z pd=reverse?maxz(off,2*q):maxz(off,qd+maxz(t+y.t.n,q)+y.q.n);Z td=pd+p,size=td+maxz(t,x.t.n+y.q.n)+1;peak=maxz(peak,size);
  if(v){
   if(size>(Z)(saved-v))nofit();
   if(!reverse&&pd>off){Z d=pd-off;y.q.d=move(y.q.d+d,y.q.d,y.q.n+y.t.n);y.t.d+=d;}if(reverse)tail_join(s,&x,&y,off,q,td,size,nt);
   else{rebase(v+size);join(s,&x,&y,v+pd,v+qd,v+td,nt);}rebase(saved);}}
 if(!v){Z k=prec(s->end-a),l=0;for(Z h=(a+b)/2;h;h/=2)l++;s->q.n=8+scaled(n,(ramanujan?82600:157500)+10035*l,100000);
  if(n>=BLOCK&&s->q.n>k)s->q.n=k;
  Z pcap=s->q.n+1-scaled(n,ramanujan?886:1575,1000);s->p.n=b==s->end?0:minz(twid*n,pcap);s->t.n=s->q.n+6;
 }else{Big*list[]={&s->p,&s->q,&s->t};for(int i=b==s->end;i<3;i++){Big*u=list[i];u->d=move(v,u->d,u->n);v+=u->n;}s->temp=v;
  if(tail&&(!a||hdr[2]-a>=(b+15)/16))save_sum(s);}
 return peak;}
F int depth(Z terms){int d=0;while(d<(twid>=4?6:4+compact)&&terms>=((Z)BLOCK<<(d+1)))d++;return d;}
F void series(Big*q,Big*t,u32*data,Z terms,Z limbs,int nt){
 prime_powers();Sum s={.b=terms,.end=terms,.data=data};if(ckpt)resume(&s);packed(&s,depth(terms),nt);u32 a=ramanujan?1103:13591409;
 *t=prod(s.q,(Big){&a,1},s.temp,nt);merge(t,s.t,ramanujan?1:-1);if(t->n<s.q.n||t->n>s.q.n+1)arith();
 Z cut=s.q.n>limbs?s.q.n-limbs:0;*q=(Big){move(data,s.q.d+cut,s.q.n-cut),s.q.n-cut};
 *t=(Big){move(data+limbs+2,t->d+cut,t->n-cut),t->n-cut};}
typedef struct{u32*t;Z tn,n;u32*y;}Root;
F void top(u32*z,Z n,const u32*x,Z m){Z k=minz(m,n);move(z+n-k,x+m-k,k);clear(z,n-k);}
F u32*sqrt_error(u32*w,u32*a,Z n,Z p,int nt){Z h=smooth(p+2);
 if(p>CUT&&h<2*p-1&&h<=plan&&3*slotsz(h)<=avail(nt)&&(p<=7*SPAN||2*energy(a,p)<=normmax)){
  clear(w,h+2);compute(w,(Big){a,p},(Big){a,p},nt,h,(Batch){0});
 }else h=p>32*SPAN?wide(w,a,p,a,p,nt,p+2):0;if(h){
  u64 c=scale(w,h,10005,1);while(c)c=scale(w,h,1,c);Z i=2*p-h;while(!w[i]){w[i]=B-1;if(++i==h)i=0;}w[i]--;
 }else{mul(w,a,p,a,p,nt);scale(w,2*p,10005,0);}
 u32*e=w+2*p-n;unsigned rem=0;for(Z i=n-p+2;i--;){u32 v=rem*B+B-1-e[i];e[i]=v/2;rem=v%2;}return e;}
F void refine(Root*r,Z n,int nt){u32*y=r->y+r->n-n;
 if(n==2){
  if(!r->t){y[0]=937109545;y[1]=9997500;}else{u32 a[3];top(a,3,r->t,r->tn);
#if defined(__SIZEOF_INT128__)
   __uint128_t t=((__uint128_t)a[2]*B+a[1])*B+a[0]+1;u64 v=((__uint128_t)B*B*B*B-1)/t;
#else
   u64 lo=0,hi=(u64)B*B;u32 d[4],w[6];memcpy(d,a,sizeof a);d[3]=scale(d,3,1,1);
   while(lo+1<hi){u64 v=lo+(hi-lo)/2;u32 z[2]={v%B,v/B};mul(w,d,4,z,2,1);if(w[4]||w[5])hi=v;else lo=v;}u64 v=lo;
#endif
   y[0]=v%B;y[1]=v/B;}
  return;}
 Z p=n==3?2:(n+1)/2+1,k=n-p+2;refine(r,p,nt);u32*a=y+n-p,*w=y+n,*e=w+p;Z cached=0;
 if(r->t){Z len=n+1,h=smooth(n+4);if(len>r->tn)arith();u32*u=r->t+r->tn-len;
  if(p>CUT&&h<=plan&&4*slotsz(h)<=avail(nt)&&(h<=14*SPAN||energy(u,len)+energy(a,p)<=normmax)){
   clear(w+p-2,len+3-p);w[p]=2;if(compute(w,(Big){u,len},(Big){a,p},nt,h,(Batch){.start=p-2}))cached=h;if(e[k-1]<B/2)return;
  }else if(p>16*SPAN&&wide(w,u,len,a,p,nt,n+4)){
   if(scale(e,k,1,2)||e[k-1]<B/2)return;
  }else{mul(w,u,len,a,p,nt);if(w[n+p]||scale(e,n,1,1))return;}
  each(i,k)e[i]=B-1-e[i];
 }else e=sqrt_error(w,a,n,p,nt);
 e=move(y-2,e,k);if(cached&&cached==smooth(n+1)&&(cached<=14*SPAN||energy(e,k)+energy(a,p)<=normmax)){
  clear(w,n+2);compute(w,(Big){e,k},(Big){NULL,p},nt,cached,(Batch){0});
 }else mul(w,e,k,a,p,nt);
 clear(e,k);unsigned cy=0;for(Z i=0;i<n&&(i<k||cy);i++){cy+=y[i]+(i<k?w[i+p]:0);y[i]=cy%B;cy/=B;}
}
F void root(void*arg,int nt){Root*r=arg;clear(r->y,r->n);refine(r,r->n,nt);}
F void dot2(u32*w,u32*tmp,Big a,Big b,Big c,Big d,Z n,int middle,int nt){
 Z h=smooth(n+4),start=middle?b.n-2:0;int fits=b.n>CUT&&h<=plan&&4*slotsz(h)<=avail(nt);u64 xnorm=0,ynorm=0;
 if(fits&&h>7*SPAN){xnorm=norm(a)+norm(b);ynorm=norm(c)+norm(d);}
 if(fits&&5*slotsz(h)<=avail(nt)&&xnorm+ynorm<=normmax){Sum x={.t=c},y={.q=d};compute(w,a,b,nt,h,(Batch){.x=&x,.y=&y,.start=start});
 }else if(fits&&(h<=14*SPAN||(xnorm<=normmax&&ynorm<=normmax))){
  if(!middle)clear(w,n+3);
  compute(w,a,b,nt,h,(Batch){.start=start});compute(w,c,d,nt,h,(Batch){.start=start});
 }else if(middle){Z room=a.n+b.n;
  if(n>32*SPAN&&room<avail(nt)){u32*z=tmpbuf();base->used+=room;
   if(wide(z,a.d,a.n,b.d,b.n,nt,n+4)){Z k=n+2-start;copy(w+start,z+start,k);if(!wide(z,c.d,c.n,d.d,d.n,nt,n+4))arith();
    addlo(w+start,z+start,k);base->used-=room;return;}
   base->used-=room;}
  Z step=(d.d-tmp)/2;muladd(w,n+2,a,b,tmp,step,nt);muladd(w,n+2,c,d,tmp,step,nt);
 }else{Big l=prod(a,b,w,nt),r=prod(c,d,tmp,nt);merge(&l,r,1);}
}
F Z tiles(Z room){Z n=room/6;return n<MINSPAN?n:smaller(n);}
F u32*upper(u32*z,Big a,Big b,Z cut,Z room,u32 factor,int nt){Z len=a.n+b.n,off=z==a.d?a.n:0;u32*buf=z+off;
 if(cut<=2*CUT||room>=off+len+cut/2){rebase(buf+len);mul(buf,a.d,a.n,b.d,b.n,nt);}else{
  int sq=a.d==b.d;u32 cy=0;Z drop=cut-4,pad=b.n-drop;len-=drop;buf=z;cut=4;if(room<len+12)nofit();
  Z step=minz(a.n,tiles(room-len))/2;u32*part=z+len,*tmp=part+step;rebase(tmp+2*step);move(z+pad,a.d,a.n);clear(z,pad);
  for(Z i=0;i<a.n;i+=step){Z u=minz(step,a.n-i),end=pad+i+u;copy(part,z+pad+i,u);clear(z+pad+i,u);z[pad+i]=cy;cy=0;
   for(Z j=sq?i:0;j<b.n;j+=step){Z v=minz(step,b.n-j),k=i+j,low=k<drop?drop-k:0;if(low>=u+v)continue;
    mul(tmp,part,u,!sq?b.d+j:i==j?part:z+pad+j,v,nt);k=k+low-drop;cy+=addblk(z+k,end-k,tmp+low,u+v-low,sq&&i!=j);}}
  if(cy)arith();}
 if(factor!=1&&scale(buf,len,factor,0))arith();
 return buf+cut;}
F Z working(Z n){Z p=(n+1)/2+2;return 2*n+3*p+(p>2*CUT?(p+1)/2:2*p)+18;}
F int pi(u32*data,Z n,Z terms,Z extra,int nt){
 Big q,t;series(&q,&t,data,terms,n+4,nt);Z p=(n+1)/2+2,m=n-p,k=m+2,size=2*p+4;Root a={t.d,t.n,p,data+2*n+14},b={NULL,0,p,a.y+p+2};
 u32*y=b.y,*w=y+p,*z,*end=a.y+size+(p+1)/2;Z room=arena+cap-w-(plan?(Z)nt*SLICE:0);
 if(nt>1&&(Z)(arena+cap-end)>=size+2+maxz(4*p,(Z)nt*SLICE)){b.y=end+2;rebase(b.y+size);pair(root,&a,&b,nt);move(y,b.y,p);
 }else{rebase(end);root(&a,nt);rebase(b.y+size);root(&b,nt);}
 Z len=n+1-(t.n-q.n);top(data,len,data,q.n);data[len]=0;top(t.d,n+1,t.d,t.n);t.d[n+1]=scale(t.d,n+1,1,1);
 move(w,upper(w,(Big){data+m,p+1},(Big){a.y,p},p,room,1,nt),p);u32*high=upper(w,(Big){w,p},(Big){y,p},p,room,1,nt);
 z=w+(p>2*CUT?minz(p,tiles(room-p)):2*p);if(high<z)high=move(z,high,p);if(negate(z,high,p,2))arith();rebase(z+p);
 dot2(data,w,(Big){data,n+1},(Big){y,p},(Big){t.d,n+1+t.d[n+1]},(Big){z,p},n,1,nt);int cy=0;
 each(i,k){int d=(int)data[p+i]-(int)t.d[i]+cy;cy=-(d<0);t.d[i]=d-cy*B;}negate(w,z,p,1);z=w;rebase(z+p);
 u32*e=copy(y,sqrt_error(data,y,n,p,nt),k);dot2(data,data+n+3,(Big){a.y,p},(Big){t.d,k},(Big){z,p},(Big){e,k},n,0,nt);
 move(data,data+p,k);u32*s=data+n;clear(s,m);copy(s+m,z,p);Big out={s,n};
 merge(&out,(Big){data,k},1);u32 integer=scale(s,n,426880u*10005u,0);if(integer!=3)arith();u32 low=0,high_gap=0;
 for(Z i=2;i<extra;i++){low|=s[i];high_gap|=B-1-s[i];}return low&&high_gap;}
F int below(u32*a,const u32*b,Z n,u32 margin){if(scale(a,n,1,margin))return 0;while(n--)if(a[n]!=b[n])return a[n]<b[n];return 0;}
F int verify_pi(u32*digits,Z m,Z terms,Z limbs,int nt){if(digits[m]!=3)return 0;
 each(i,m)if(digits[i]>=B)return 0;
 Big q,t;Z len=limbs+1,gap=len-m;u32*step=digits+m+1,*v=step+gap+1;series(&q,&t,v,terms,limbs,nt);if(q.n!=limbs)return 0;
 u32*x=t.d,*d=x+len;Z room=arena+cap-x-(plan?(Z)nt*SLICE:0);Big width={step,t.n-m};copy(step,t.d+m,width.n);
 enum{MARGIN=1000000};u32 twice=2*MARGIN;merge(&width,(Big){&twice,1},-1);u32*buf=upper(x,t,(Big){digits,m+1},m,room,1,nt);
 if(t.n==len&&buf[len])return 0;
 if(scale(move(x,buf,len),len,1,MARGIN))return 0;
 if(d+2*gap+1>arena)rebase(d+2*gap+1);
 mul(d,x+len-gap,gap,step,width.n,nt);d[gap+width.n]=scale(d,gap+width.n,16,0);copy(step,d+gap,width.n+1);Big a={x,len};
 buf=upper(x,a,a,len,room,8,nt);v[limbs]=0;each(i,len){x[i]=v[i];v[i]=buf[i];}move(x,upper(x,a,a,len,room,96059601,nt),len);
 if(!below(v,x,len,1))return 0;
 u32 cy=addlo(v,step,width.n+1);return!scale(v+width.n+1,len-width.n-1,1,cy)&&below(x,v,len,2);}
F int finish_output(void){if(ferror(stdout)||fclose(stdout))fail("cannot write output");return 0;}
F int print_pi(const u32*x,Z n){
#ifdef _WIN32
 if(_setmode(_fileno(stdout),_O_BINARY)==-1)fail("cannot set binary output");
#endif
 char buf[9*3072+1],triples[1000][4]={0};
 for(int i=0;i<1000;i++){triples[i][0]='0'+i/100;triples[i][1]='0'+i/10%10;triples[i][2]='0'+i%10;}fputs(n?"3.":"3",stdout);
 while(n){Z k=minz(n,sizeof buf-1);
  for(Z len=0;len<k;len+=9){
   u32 v=*--x;if(v>=B)fail("invalid decimal limb");memcpy(buf+len,triples[v/1000000],4);memcpy(buf+len+3,triples[v/1000%1000],4);
   memcpy(buf+len+6,triples[v%1000],4);}
  if(fwrite(buf,1,k,stdout)!=k)fail("cannot write output");
  n-=k;}
 putchar('\n');return finish_output();}
F u64 parse(const char*s,u64 unit){if(*s<'0'||*s>'9')return UINT64_MAX;
 char*end;u64 n=strtoull(s,&end,10);if(*end){
  if(end[1])return UINT64_MAX;
  const char*units="bkmgt",*p=strchr(units,*end|32);if(!p||(p==units&&unit==1))return UINT64_MAX;unit=1;
  for(const char*q=units;q<p;q++)unit*=1000;}
 return n>UINT64_MAX/unit?UINT64_MAX:n*unit;}
F Z term_limbs(u64 n){return 1+(n>240)+(n>240375)+(n>240374928)+(n>240374928385ULL)+(n>240374928384568ULL);}
#ifdef __linux__
F u64 metric(const char*dir,const char*name,const char*key,u64 fallback){
 char path[PATH_MAX+32],line[160];sprintf(path,"%s/%s",dir,name);FILE*f=fopen(path,"r");if(!f)return fallback;
 if(!key){unsigned long long q,t;if(fscanf(f,"%llu%llu",&q,&t)==2&&q&&t)fallback=(q-1)/t+1;}else while(fgets(line,sizeof line,f)){
  Z n=strlen(key);if(strncmp(line,key,n))continue;char*end;u64 v=strtoull(line+n,&end,10);if(end!=line+n)fallback=v;break;}
 fclose(f);return fallback;}
F u64 cglimit(u64 bound,int cpu){
 char group[PATH_MAX]="/sys/fs/cgroup",*root=group+strlen(group);FILE*f=fopen("/proc/self/cgroup","r");
 if(f){char line[PATH_MAX+4];
  while(fgets(line,sizeof line,f)){
   if(strncmp(line,"0::/",4))continue;
   Z n=strcspn(line+3,"\n");
   if(line[3+n]&&n>1&&n<sizeof group-(root-group)&&!strstr(line,"/../")&&!strstr(line,"/..\n"))memcpy(root,line+3,n);
   break;}
  fclose(f);}
 for(;;){u64 lim=cpu?metric(group,"cpu.max",NULL,bound):metric(group,"memory.max","",UINT64_MAX);
  if(!cpu&&lim!=UINT64_MAX){u64 used=metric(group,"memory.current","",0),cached=metric(group,"memory.stat","inactive_file ",0);
   used=used>cached?used-cached:0;lim=lim>used?lim-used:0;}
  if(lim<bound)bound=lim;
  if(!*root||bound<=(u64)cpu)return bound;
  *strrchr(root,'/')=0;}
}
#endif
F u64 memory(const char*dir){u64 bytes=SIZE_MAX;
 if(dir){const char*error=dir==ckpt?"cannot access checkpoint directory":"cannot access scratch directory";
#ifdef _WIN32
  ULARGE_INTEGER space;DWORD attr=GetFileAttributesA(dir);
  if(attr==INVALID_FILE_ATTRIBUTES||!(attr&FILE_ATTRIBUTE_DIRECTORY)||!GetDiskFreeSpaceExA(dir,&space,NULL,NULL))fail(error);
  return space.QuadPart;
#else
  struct statvfs fs;struct stat st;if(stat(dir,&st)||!S_ISDIR(st.st_mode)||access(dir,W_OK|X_OK)||statvfs(dir,&fs))fail(error);
  return(u64)fs.f_frsize*fs.f_bavail;
#endif
 }
#ifdef _WIN32
 MEMORYSTATUSEX m={0};m.dwLength=sizeof m;if(GlobalMemoryStatusEx(&m)){
  bytes=m.ullAvailPhys;if(m.ullAvailPageFile<bytes)bytes=m.ullAvailPageFile;if(m.ullAvailVirtual<bytes)bytes=m.ullAvailVirtual;}
#elif defined(__APPLE__)
 mach_port_t host=mach_host_self();vm_statistics64_data_t vm;mach_msg_type_number_t cnt=HOST_VM_INFO64_COUNT;
 if(host_statistics64(host,HOST_VM_INFO64,(host_info64_t)&vm,&cnt)==KERN_SUCCESS)
  bytes=((u64)vm.free_count+vm.inactive_count)*vm_page_size;
 mach_port_deallocate(mach_task_self(),host);
#elif defined(_SC_PHYS_PAGES)
 long pages=sysconf(_SC_PHYS_PAGES),size=sysconf(_SC_PAGESIZE);if(pages>0&&size>0)bytes=(u64)pages*size;
#endif
#ifdef __linux__
 u64 kb=metric("/proc","meminfo","MemAvailable:",UINT64_MAX);if(kb<bytes/1024)bytes=kb*1024;bytes=cglimit(bytes,0);
#endif
 return bytes;}
F int workers(u64 n){int jobs=1;while(jobs<MAX_WORKERS&&(u64)jobs*jobs*9000<=n)jobs=minz(2*jobs,MAX_WORKERS);
#ifdef __linux__
 if(jobs>1)jobs=(int)cglimit(jobs,1);
#endif
 return jobs;}
F Z word_budget(u64 places,u64 bytes){
 if(tmpdir||!bytes){u64 space=memory(tmpdir);if(!bytes){bytes=places*6+262144;space-=space/4;}if(space<bytes)bytes=space;}
#ifndef _WIN32
 struct rlimit lim;if(tmpdir&&!getrlimit(RLIMIT_FSIZE,&lim)&&lim.rlim_cur!=RLIM_INFINITY&&lim.rlim_cur<bytes)bytes=lim.rlim_cur;
#endif
 return(bytes<PTRDIFF_MAX?bytes:PTRDIFF_MAX)/sizeof(u32);}
F Z configure(Z keep,Z allowed,int nt){
 Z low=(Z)nt*SLICE;extent=maxspan(allowed,nt);plan=minz(smooth(keep+keep/2+24),LANES*extent);while(extent>plan)extent/=2;
 Z tab=extent/2;cap=nt==1&&plan<LANES*extent?4*slotsz(plan):6*plan;if(keep>2*plan)cap=4*plan+2*keep;
#if defined(__SIZEOF_INT128__)&&SIZE_MAX>UINT32_MAX
 if(keep>32*SPAN)cap=maxz(cap,12*keep);
#endif
 cap=minz(maxz(cap,low),allowed-3*tab);return tab;}
F int report(Z places,int nt,Z words,Z need){
 printf("places=%zu threads=%d workspace_bytes=%zu minimum_bytes=%zu\n",places,nt,words*sizeof(u32),need*sizeof(u32));
 return finish_output();}
F Z layout(Z n,Z m,Z terms,Z check,int tight){
 compact=tight;Sum tree={.b=terms,.end=terms};Z fixed=maxz(working(n),packed(&tree,depth(terms),1));
 if(check){ramanujan=1;tree=(Sum){.b=check,.end=check};Z len=n+5,spare=m>2*CUT&&len-m<=m?1:len;
  Z verify=(len+1-m)+maxz(3*len+spare+1,packed(&tree,depth(check),1));fixed=maxz(fixed,m+1+verify);ramanujan=0;}
 return fixed;}
F int calculate(Z places,int jobs,u64 bytes,int dry,int verify,int silent){if(ckpt)memory(ckpt);
 if(!places){if(tmpdir)memory(tmpdir);return silent?0:dry?report(0,1,0,0):print_pi(NULL,0);}if(dry&&tmpdir)tmpname(0);
 Z m=(places+8)/9,lim=word_budget(places,bytes),budget=lim;if(!jobs)jobs=workers(places);long cnt=jobs>1?cores():1;
 if(jobs>cnt)jobs=cnt>0?(int)cnt:1;
 u32*data;Z n;for(Z extra=4;;){
  if(extra>SIZE_MAX/256)fail("out of memory");
  n=m+extra;Z terms=scaled(n,450,709)+3;Z check=verify?scaled(n+4,500,443)+7:0,longest=maxz(terms,check);twid=term_limbs(longest);
  if(dry&&ckpt)ckname(longest,verify);
  Z fixed=layout(n,m,terms,check,0),least=fixed;if(longest>=1024){
   Z tight=layout(n,m,terms,check,1);if(tight<least)least=tight;compact=tight<fixed&&budget<fixed+2*n;if(compact)fixed=tight;}
  int direct=(twid+3)*longest<=2*CUT;Z need=least+(direct?0:MINTAB+SLICE);
  if(need>PTRDIFF_MAX/sizeof(u32))fail("workspace exceeds address space");
  if(need>budget){fprintf(stderr,"pi: need at least %zu bytes of workspace\n",need*sizeof(u32));return 1;}
  Z maxjobs=direct?1:(budget-fixed-MINTAB)/SLICE;int nt=(int)minz(maxjobs,jobs);
  cap=plan=0;Z tab=direct?0:configure(prec(terms),budget-fixed,nt);Z words=fixed+cap+3*tab;
  if(dry)return silent?0:report(places,nt,words,need);
  data=allocate(words);if(!data){if(words<=need)fail("out of memory");budget=need+(words-need)/2;continue;}
  nt=pool_start(nt);arena=data+fixed;if(tab)tables(nt);int done=pi(data,n,terms,extra,nt);
  if(done&&verify){move(data,data+2*n-m,m);data[m]=3;ramanujan=1;rebase(data+fixed);
   if(!verify_pi(data,m,check,n+4,nt)){pool_stop();release(data);fail("verification failed");}}
  pool_stop();if(done)break;release(data);arena=NULL;budget=lim;extra*=2;}
 if(!silent){Z end=verify?m:2*n;
#ifndef _WIN32
  if(tmpdir)(void)ftruncate(scratch_fd,(off_t)end*4);
#endif
  print_pi(data+end,places);}
 release(data);return 0;}
F int usage(FILE*f){
 fprintf(f,"usage: pi [places] [-j threads] [-m MB] [-d dir] [-c dir] [-s] [--verify] [--dry-run]\n"
      "Print pi truncated to the requested decimal places (default 100).\n"
      "  -j N       Use up to N threads (1-%d, default auto).\n"
      "  -m N       Limit workspace to N MB (default auto, suffix B for bytes).\n"
      "  -d DIR     Back the workspace with a temporary file in DIR.\n"
      "  -c DIR     Save and resume series checkpoints in DIR.\n"
      "  -s         Suppress digits and dry-run output (also --silent).\n"
      "  --verify   Check all places with Ramanujan's series.\n"
      "  --dry-run  Show planned threads and workspace without calculating pi.\n"
      "Places and workspace accept K, M, G and T in powers of 1000.\n",MAX_WORKERS);
 return f==stderr||finish_output();}
int main(int argc,char**argv){u64 places=100,bytes=0;int seen=0,jobs=0,dry=0,verify=0,silent=0;
 for(int i=1;i<argc;i++){const char*s=argv[i];if(!strcmp(s,"-h")||!strcmp(s,"--help"))return usage(stdout);
  if((!strcmp(s,"-s")||!strcmp(s,"--silent"))&&!silent){silent=1;continue;}
  if(!strcmp(s,"--verify")&&!verify){verify=1;continue;}if(!strcmp(s,"--dry-run")&&!dry){dry=1;continue;}
  if(*s!='-'){places=parse(s,1);if(seen++||places>SIZE_MAX/(sizeof(Z)==4?4:16))return usage(stderr);continue;}char option=s[1];
  if(!option||!strchr("jmdc",option))return usage(stderr);
  s=s[2]?s+2:argv[++i];if(!s||!*s)return usage(stderr);if(option=='d'||option=='c'){
   const char**path=option=='d'?&tmpdir:&ckpt;if(*path)return usage(stderr);*path=s;
  }else if(option=='j'){u64 v=parse(s,1);if(jobs||!v||v>MAX_WORKERS)return usage(stderr);jobs=(int)v;
  }else if(bytes||!(bytes=parse(s,1000000))||bytes==UINT64_MAX)return usage(stderr);}
 return calculate((Z)places,jobs,bytes,dry,verify,silent);}
