/* yuta -- a minimalist compiler for a bicartesian-closed categorical language.
 *
 * Single-file C11 implementation.  See README.md for the language definition.
 * Pipeline: scannerless parser -> elaborate literals -> desugar to a small core
 * calculus -> unification type checker (dependent bits sizes/tags, affine
 * usage check, acyclicity check) -> architecture-neutral assembly.
 * The compiler knows NO architecture: it emits plain assembly text made
 * of labels, call/ret, .dw/.cell data and calls to __yuta_* ABI routines
 * (defined by the backend library for the selected --arch); specialized
 * assembler tools (gasm, smasm, ...) assemble that text.  Raw asm blocks
 * and header/footer layers from libraries pass through verbatim.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <ctype.h>
#include <stdint.h>

/* ------------------------------------------------------------------ utils */
static void *xmalloc(size_t n){ void *p=malloc(n?n:1); if(!p){fprintf(stderr,"yuta: out of memory\n"); exit(1);} return p; }
static void *xrealloc(void *p,size_t n){ void *q=realloc(p,n?n:1); if(!q){fprintf(stderr,"yuta: out of memory\n"); exit(1);} return q; }
static char *xstrdup(const char *s){ size_t n=strlen(s); char *p=xmalloc(n+1); memcpy(p,s,n+1); return p; }
static char *xstrndup2(const char *s,size_t n){ char *p=xmalloc(n+1); memcpy(p,s,n); p[n]=0; return p; }

typedef struct { char *s; size_t len,cap; } StrBuf;
static void sb_init(StrBuf *b){ b->cap=256; b->len=0; b->s=xmalloc(b->cap); b->s[0]=0; }
static void sb_need(StrBuf *b,size_t extra){ if(b->len+extra+1>b->cap){ while(b->len+extra+1>b->cap) b->cap*=2; b->s=xrealloc(b->s,b->cap);} }
static void sb_addn(StrBuf *b,const char *s,size_t n){ sb_need(b,n); memcpy(b->s+b->len,s,n); b->len+=n; b->s[b->len]=0; }
static void sb_adds(StrBuf *b,const char *s){ sb_addn(b,s,strlen(s)); }
static void sb_addf(StrBuf *b,const char *fmt,...){
  char tmp[4096]; va_list ap; va_start(ap,fmt); vsnprintf(tmp,sizeof tmp,fmt,ap); va_end(ap); sb_adds(b,tmp); }

static const char *g_filename="<stdin>";
static void emitDiagSnippet(const char *file,int line,int col){
  if(!file||line<=0) return;
  FILE *f=fopen(file,"rb");
  if(!f) return;
  char buf[1024]; int cur=0; int found=0;
  while(fgets(buf,sizeof buf,f)){
    cur++;
    if(cur==line){ found=1; break; }
  }
  fclose(f);
  if(!found) return;
  size_t len=strlen(buf);
  while(len>0&&(buf[len-1]=='\n'||buf[len-1]=='\r')) buf[--len]=0;
  int width=1;
  for(int n=line;n>=10;n/=10) width++;
  fprintf(stderr,"%*s--> %s:%d:%d\n",width,"",file,line,col>0?col:1);
  fprintf(stderr,"%*s |\n",width,"");
  fprintf(stderr,"%*d | %s\n",width,line,buf);
  fprintf(stderr,"%*s | ",width,"");
  int c=col>1?col:1;
  for(int i=1;i<c;i++) fputc((i-1<(int)len&&buf[i-1]=='\t')?'\t':' ',stderr);
  fprintf(stderr,"^\n");
}
static void die_at(const char *file,int line,int col,const char *fmt,...){
  fprintf(stderr,"%s:%d:%d: error: ",file,line,col);
  va_list ap; va_start(ap,fmt); vfprintf(stderr,fmt,ap); va_end(ap);
  fputc('\n',stderr);
  emitDiagSnippet(file,line,col);
  exit(1);
}
static void warn_at(const char *file,int line,int col,const char *fmt,...){
  fprintf(stderr,"%s:%d:%d: warning: ",file,line,col);
  va_list ap; va_start(ap,fmt); vfprintf(stderr,fmt,ap); va_end(ap);
  fputc('\n',stderr);
  emitDiagSnippet(file,line,col);
}
#define DIE(line,col,...) die_at(g_filename,(line),(col),__VA_ARGS__)

/* generic growable pointer array macro helpers (manual where needed) */

/* ------------------------------------------------------------ type objects */
enum { TY_VAR, TY_UNIT, TY_EMPTY, TY_INTERVAL, TY_PROD, TY_SUM, TY_ARROW,
       TY_BITS, TY_INLET, TY_OUTLET, TY_PATH, TY_PI, TY_NATSORT, TY_TAGSORT,
       TY_UNIVERSE, TY_TERM, TY_EL /* a type indexed by a closed core term */ };
typedef struct Ty Ty; typedef struct TyVar TyVar; typedef struct NatVar NatVar; typedef struct TagVar TagVar;
typedef struct NatExpr NatExpr; typedef struct TagExpr TagExpr; typedef struct Core Core;
/* Core is defined after the surface AST.  Type indices deliberately refer
   to it through pointers: this keeps the type and term representations
   mutually recursive without duplicating the term language. */
static Core *cloneCore(Core *e);
static Core *normaliseCore(Core *e);
static int coreTermsEqual(Core *a,Core *b);
static void prettyCore(StrBuf *b,Core *e);
struct TyVar { int id; int rigid; Ty *link; char *name; };
struct NatVar { int id; int rigid; NatExpr *link; char *name; };
struct TagVar { int id; int rigid; TagExpr *link; char *name; };
enum { NK_LIT, NK_VAR, NK_ADD, NK_MUL };
struct NatExpr { int kind; long long lit; NatVar *var; NatExpr *a,*b; };
enum { TK_LITTAG, TK_TAGVAR };
struct TagExpr { int kind; char *lit; TagVar *var; };
struct Ty {
  int kind; TyVar *var; Ty *a,*b; NatExpr *nat; TagExpr *tag;
  Ty *binderTy; NatVar *piNat; TagVar *piTag; Ty *body; /* TY_PI */
  char *elName; /* legacy TY_EL spelling; resolved to term before checking */
  Core *term;   /* TY_TERM/TY_EL index, and TY_PATH left endpoint */
  Core *termB;  /* TY_PATH right endpoint */
  Ty *typeA,*typeB; /* Path U A B: endpoints are types in the universe */
  int line,col; /* source location for deferred index resolution */
};
static int g_nextTyVar=1, g_nextNatVar=1, g_nextTagVar=1;
static TyVar *newTyVar(const char *name,int rigid){ TyVar *v=xmalloc(sizeof *v); memset(v,0,sizeof *v); v->id=g_nextTyVar++; v->rigid=rigid; v->name=xstrdup(name?name:""); return v; }
static NatVar *newNatVar(const char *name,int rigid){ NatVar *v=xmalloc(sizeof *v); memset(v,0,sizeof *v); v->id=g_nextNatVar++; v->rigid=rigid; v->name=xstrdup(name?name:""); return v; }
static TagVar *newTagVar(const char *name,int rigid){ TagVar *v=xmalloc(sizeof *v); memset(v,0,sizeof *v); v->id=g_nextTagVar++; v->rigid=rigid; v->name=xstrdup(name?name:""); return v; }
static Ty *mkTy(int kind){ Ty *t=xmalloc(sizeof *t); memset(t,0,sizeof *t); t->kind=kind; return t; }
static Ty *mkVarTy(TyVar *v){ Ty *t=mkTy(TY_VAR); t->var=v; return t; }
static Ty *mkBin(int kind,Ty *a,Ty *b){ Ty *t=mkTy(kind); t->a=a; t->b=b; return t; }
static NatExpr *mkNatLit(long long v){ NatExpr *e=xmalloc(sizeof *e); memset(e,0,sizeof *e); e->kind=NK_LIT; e->lit=v; return e; }
static NatExpr *mkNatVarE(NatVar *v){ NatExpr *e=xmalloc(sizeof *e); memset(e,0,sizeof *e); e->kind=NK_VAR; e->var=v; return e; }
static NatExpr *mkNatBin(int kind,NatExpr *a,NatExpr *b){ NatExpr *e=xmalloc(sizeof *e); memset(e,0,sizeof *e); e->kind=kind; e->a=a; e->b=b; return e; }
static Ty *mkBitsNat(NatExpr *n){ Ty *t=mkTy(TY_BITS); t->nat=n; return t; }
static Ty *mkBitsLit(long long n){ return mkBitsNat(mkNatLit(n)); }
static TagExpr *mkTagLit(const char *s){ TagExpr *e=xmalloc(sizeof *e); memset(e,0,sizeof *e); e->kind=TK_LITTAG; e->lit=xstrdup(s); return e; }
static TagExpr *mkTagVarE(TagVar *v){ TagExpr *e=xmalloc(sizeof *e); memset(e,0,sizeof *e); e->kind=TK_TAGVAR; e->var=v; return e; }
static Ty *mkTagged(int kind,TagExpr *tg){ Ty *t=mkTy(kind); t->tag=tg; return t; }
static Ty *tyUnit(void){ return mkTy(TY_UNIT); }
static Ty *tyEmpty(void){ return mkTy(TY_EMPTY); }
static Ty *tyInterval(void){ return mkTy(TY_INTERVAL); }
static Ty *tyUniverse(void){ return mkTy(TY_UNIVERSE); }
static Ty *tyNatSort(void){ return mkTy(TY_NATSORT); }
static Ty *tyEl(const char *name){ Ty *t=mkTy(TY_EL); t->elName=xstrdup(name); return t; }
static Ty *tyElTerm(Core *term){ Ty *t=mkTy(TY_EL); t->term=term; return t; }
static Ty *tyTagSort(void){ return mkTy(TY_TAGSORT); }

static Ty *resolveTy(Ty *t){ int guard=0; while(t && t->kind==TY_VAR && t->var->link){ if(++guard>100000) break; t=t->var->link; } return t; }
static TagExpr *resolveTag(TagExpr *e){ int guard=0; while(e && e->kind==TK_TAGVAR && e->var->link){ if(++guard>100000) break; e=e->var->link; } return e; }
static int isUniversePath(Ty *t){
  t=resolveTy(t); if(!t||t->kind!=TY_PATH) return 0;
  Ty *carrier=resolveTy(t->a); return carrier&&carrier->kind==TY_UNIVERSE;
}

/* --- cloning types with variable maps --- */
typedef struct { void **src; void **dst; int n,cap; } PtrMap;
static void mapPut(PtrMap *m,void *s,void *d){ if(m->n>=m->cap){ m->cap=m->cap?m->cap*2:16; m->src=xrealloc(m->src,m->cap*sizeof(void*)); m->dst=xrealloc(m->dst,m->cap*sizeof(void*)); } m->src[m->n]=s; m->dst[m->n]=d; m->n++; }
static void *mapGet(PtrMap *m,void *s){ for(int i=0;i<m->n;i++) if(m->src[i]==s) return m->dst[i]; return NULL; }
typedef struct { PtrMap ty,nat,tag; PtrMap tySubstSrc; Ty **tySubstDst; int nTySubst; int piRigid; } CloneCtx;
static Ty *cloneTy(CloneCtx *c,Ty *t);
static NatExpr *cloneNat(CloneCtx *c,NatExpr *e){
  if(!e) return NULL;
  if(e->kind==NK_LIT) return mkNatLit(e->lit);
  if(e->kind==NK_VAR){
    if(e->var->link) return cloneNat(c,e->var->link);
    void *d=mapGet(&c->nat,e->var); NatVar *v=d?(NatVar*)d:e->var; return mkNatVarE(v);
  }
  return mkNatBin(e->kind,cloneNat(c,e->a),cloneNat(c,e->b));
}
static TagExpr *cloneTag(CloneCtx *c,TagExpr *e){
  if(!e) return NULL;
  if(e->kind==TK_LITTAG) return mkTagLit(e->lit);
  if(e->var->link) return cloneTag(c,e->var->link);
  void *d=mapGet(&c->tag,e->var); TagVar *v=d?(TagVar*)d:e->var; return mkTagVarE(v);
}
static Ty *cloneTy(CloneCtx *c,Ty *t){
  if(!t) return NULL;
  t=resolveTy(t);
  if(t->kind==TY_VAR){
    for(int i=0;i<c->nTySubst;i++) if(c->tySubstSrc.src[i]==t->var) return c->tySubstDst[i];
    void *d=mapGet(&c->ty,t->var); return mkVarTy(d?(TyVar*)d:t->var);
  }
  Ty *r=mkTy(t->kind); *r=*t;
  if(t->kind==TY_PROD||t->kind==TY_SUM||t->kind==TY_ARROW){ r->a=cloneTy(c,t->a); r->b=cloneTy(c,t->b); }
  else if(t->kind==TY_PATH){ r->a=cloneTy(c,t->a); r->term=cloneCore(t->term); r->termB=cloneCore(t->termB); r->typeA=cloneTy(c,t->typeA); r->typeB=cloneTy(c,t->typeB); }
  else if(t->kind==TY_TERM||t->kind==TY_EL){ r->term=cloneCore(t->term); }
  else if(t->kind==TY_BITS){ r->nat=cloneNat(c,t->nat); }
  else if(t->kind==TY_INLET||t->kind==TY_OUTLET){ r->tag=cloneTag(c,t->tag); }
  else if(t->kind==TY_PI){
    r->binderTy=cloneTy(c,t->binderTy);
    NatVar *pn=NULL; TagVar *pt=NULL;
    if(t->piNat){
      void *d=mapGet(&c->nat,t->piNat);
      if(d) pn=(NatVar*)d;
      else { pn=newNatVar(t->piNat->name,c->piRigid); mapPut(&c->nat,t->piNat,pn); }
    }
    if(t->piTag){
      void *d=mapGet(&c->tag,t->piTag);
      if(d) pt=(TagVar*)d;
      else { pt=newTagVar(t->piTag->name,c->piRigid); mapPut(&c->tag,t->piTag,pt); }
    }
    r->piNat=pn; r->piTag=pt; r->body=cloneTy(c,t->body);
  }
  return r;
}
/* collect scheme variables (excluding Pi-bound ones) */
typedef struct { TyVar **tv; int ntv,ctv; NatVar **nv; int nnv,cnv; TagVar **gv; int ngv,cgv; } SchemeVars;
static int ptrArrHas(void **arr,int n,void *p){ for(int i=0;i<n;i++) if(arr[i]==p) return 1; return 0; }
static void collectNatVars(NatExpr *e,SchemeVars *s,NatVar **ex,int nEx){
  if(!e) return;
  if(e->kind==NK_VAR){
    NatVar *v=e->var; while(v->link){ NatExpr *l=v->link; if(l->kind!=NK_VAR) { collectNatVars(l,s,ex,nEx); return; } v=l->var; }
    if(!ptrArrHas((void**)s->nv,s->nnv,v)&&!ptrArrHas((void**)ex,nEx,v)){
      if(s->nnv>=s->cnv){s->cnv=s->cnv?s->cnv*2:8; s->nv=xrealloc(s->nv,s->cnv*sizeof(void*));} s->nv[s->nnv++]=v;
    }
    return;
  }
  collectNatVars(e->a,s,ex,nEx); collectNatVars(e->b,s,ex,nEx);
}
static void collectVars(Ty *t,SchemeVars *s,NatVar **exN,int nExN,TagVar **exG,int nExG,TyVar **exT,int nExT){
  t=resolveTy(t); if(!t) return;
  switch(t->kind){
  case TY_VAR:
    if(!ptrArrHas((void**)s->tv,s->ntv,t->var)&&!ptrArrHas((void**)exT,nExT,t->var)){
      if(s->ntv>=s->ctv){s->ctv=s->ctv?s->ctv*2:8; s->tv=xrealloc(s->tv,s->ctv*sizeof(void*));} s->tv[s->ntv++]=t->var;
    } return;
  case TY_PI: {
    NatVar *nn[128]; TagVar *ng[128]; TyVar *nt[128]; int a=0,b=0,d=0;
    for(int i=0;i<nExN&&a<128;i++) nn[a++]=exN[i];
    for(int i=0;i<nExG&&b<128;i++) ng[b++]=exG[i];
    for(int i=0;i<nExT&&d<128;i++) nt[d++]=exT[i];
    if(t->piNat&&a<128) nn[a++]=t->piNat;
    if(t->piTag&&b<128) ng[b++]=t->piTag;
    Ty *bt=resolveTy(t->binderTy);
    if(bt&&bt->kind==TY_VAR&&d<128) nt[d++]=bt->var;
    collectVars(t->binderTy,s,nn,a,ng,b,nt,d);
    collectVars(t->body,s,nn,a,ng,b,nt,d);
    return; }
  case TY_PROD: case TY_SUM: case TY_ARROW:
    collectVars(t->a,s,exN,nExN,exG,nExG,exT,nExT);
    collectVars(t->b,s,exN,nExN,exG,nExG,exT,nExT); return;
  case TY_PATH:
    collectVars(t->a,s,exN,nExN,exG,nExG,exT,nExT);
    collectVars(t->typeA,s,exN,nExN,exG,nExG,exT,nExT);
    collectVars(t->typeB,s,exN,nExN,exG,nExG,exT,nExT); return;
  case TY_BITS: collectNatVars(t->nat,s,exN,nExN); return;
  case TY_INLET: case TY_OUTLET: {
    TagExpr *e=t->tag; while(e&&e->kind==TK_TAGVAR&&e->var->link) e=e->var->link;
    if(e&&e->kind==TK_TAGVAR&&!ptrArrHas((void**)s->gv,s->ngv,e->var)&&!ptrArrHas((void**)exG,nExG,e->var)){
      if(s->ngv>=s->cgv){s->cgv=s->cgv?s->cgv*2:8; s->gv=xrealloc(s->gv,s->cgv*sizeof(void*));} s->gv[s->ngv++]=e->var;
    } return; }
  default: return;
  }
}
static SchemeVars schemeOf(Ty *t){ SchemeVars s; memset(&s,0,sizeof s); collectVars(t,&s,NULL,0,NULL,0,NULL,0); return s; }
static Ty *instantiateScheme(Ty *scheme,SchemeVars *sv){
  CloneCtx c; memset(&c,0,sizeof c); c.piRigid=1;
  for(int i=0;i<sv->ntv;i++) mapPut(&c.ty,sv->tv[i],newTyVar(sv->tv[i]->name,0));
  for(int i=0;i<sv->nnv;i++) mapPut(&c.nat,sv->nv[i],newNatVar(sv->nv[i]->name,0));
  for(int i=0;i<sv->ngv;i++) mapPut(&c.tag,sv->gv[i],newTagVar(sv->gv[i]->name,0));
  return cloneTy(&c,scheme);
}
static Ty *rigidifyScheme(Ty *scheme,SchemeVars *sv){
  CloneCtx c; memset(&c,0,sizeof c); c.piRigid=1;
  for(int i=0;i<sv->ntv;i++) mapPut(&c.ty,sv->tv[i],newTyVar(sv->tv[i]->name,1));
  for(int i=0;i<sv->nnv;i++) mapPut(&c.nat,sv->nv[i],newNatVar(sv->nv[i]->name,1));
  for(int i=0;i<sv->ngv;i++) mapPut(&c.tag,sv->gv[i],newTagVar(sv->gv[i]->name,1));
  return cloneTy(&c,scheme);
}

/* --- nat affine forms & unification --- */
typedef struct { NatVar *var; long long coeff; } AffTerm;
typedef struct { AffTerm *t; int n,cap; long long konst; } Aff;
static int g_errLine=1,g_errCol=1;
static void affAddTerm(Aff *a,NatVar *v,long long c){
  if(c==0) return;
  for(int i=0;i<a->n;i++) if(a->t[i].var==v){ a->t[i].coeff+=c; if(a->t[i].coeff==0){ a->t[i]=a->t[a->n-1]; a->n--; } return; }
  if(a->n>=a->cap){ a->cap=a->cap?a->cap*2:8; a->t=xrealloc(a->t,a->cap*sizeof(AffTerm)); }
  a->t[a->n].var=v; a->t[a->n].coeff=c; a->n++;
}
static Aff affineOf(NatExpr *e){
  Aff r; memset(&r,0,sizeof r); if(!e) return r;
  if(e->kind==NK_LIT){ r.konst=e->lit; return r; }
  if(e->kind==NK_VAR){
    NatVar *v=e->var;
    if(v->link) return affineOf(v->link);
    affAddTerm(&r,v,1); return r;
  }
  if(e->kind==NK_ADD){ Aff a=affineOf(e->a), b=affineOf(e->b); r.konst=a.konst+b.konst; for(int i=0;i<a.n;i++) affAddTerm(&r,a.t[i].var,a.t[i].coeff); for(int i=0;i<b.n;i++) affAddTerm(&r,b.t[i].var,b.t[i].coeff); return r; }
  /* NK_MUL */
  { Aff a=affineOf(e->a), b=affineOf(e->b);
    if(a.n==0&&b.n==0){ r.konst=a.konst*b.konst; return r; }
    if(a.n==0){ r.konst=0; for(int i=0;i<b.n;i++) affAddTerm(&r,b.t[i].var,b.t[i].coeff*a.konst); r.konst=b.konst*a.konst; return r; }
    if(b.n==0){ for(int i=0;i<a.n;i++) affAddTerm(&r,a.t[i].var,a.t[i].coeff*b.konst); r.konst=a.konst*b.konst; return r; }
    DIE(g_errLine,g_errCol,"non-linear size expression (product of two variables) is not supported");
    return r; }
}
static NatExpr *affToNat(Aff *a){
  NatExpr *r=mkNatLit(a->konst); int first=(a->konst==0);
  for(int i=0;i<a->n;i++){
    NatExpr *term = (a->t[i].coeff==1)? mkNatVarE(a->t[i].var) : mkNatBin(NK_MUL,mkNatLit(a->t[i].coeff),mkNatVarE(a->t[i].var));
    if(first&&a->konst==0){ r=term; first=0; }
    else r=mkNatBin(NK_ADD,r,term);
    if(a->konst==0) first=0;
  }
  return r;
}
static int affHasVar(Aff *a,NatVar *v){ for(int i=0;i<a->n;i++) if(a->t[i].var==v) return 1; return 0; }
/* Definitional equality uses the same structural rules as unification but
   never assigns a variable.  In particular, distinct free variables are
   not made equal merely to justify a reflexive path. */
static int g_defEq=0;
static int unifyNat(NatExpr *ea,NatExpr *eb){
  Aff a=affineOf(ea), b=affineOf(eb);
  if(!g_defEq&&a.n==1&&a.konst==0&&a.t[0].coeff==1&&!a.t[0].var->rigid&&!a.t[0].var->link&&!affHasVar(&b,a.t[0].var)){ a.t[0].var->link=affToNat(&b); return 1; }
  if(!g_defEq&&b.n==1&&b.konst==0&&b.t[0].coeff==1&&!b.t[0].var->rigid&&!b.t[0].var->link&&!affHasVar(&a,b.t[0].var)){ b.t[0].var->link=affToNat(&a); return 1; }
  if(a.konst!=b.konst||a.n!=b.n) return 0;
  for(int i=0;i<a.n;i++){
    int ok=0; for(int j=0;j<b.n;j++) if(b.t[j].var==a.t[i].var&&b.t[j].coeff==a.t[i].coeff) ok=1;
    if(!ok) return 0;
  }
  return 1;
}
static int unifyTag(TagExpr *ea,TagExpr *eb){
  ea=resolveTag(ea); eb=resolveTag(eb);
  if(ea==eb) return 1;
  if(ea->kind==TK_TAGVAR&&eb->kind==TK_TAGVAR&&ea->var==eb->var) return 1;
  if(!g_defEq&&ea->kind==TK_TAGVAR&&!ea->var->rigid&&!ea->var->link){ ea->var->link=eb; return 1; }
  if(!g_defEq&&eb->kind==TK_TAGVAR&&!eb->var->rigid&&!eb->var->link){ eb->var->link=ea; return 1; }
  if(ea->kind==TK_LITTAG&&eb->kind==TK_LITTAG) return strcmp(ea->lit,eb->lit)==0;
  return 0;
}
static int tyOccurs(TyVar *v,Ty *t);
static int tyOccurs(TyVar *v,Ty *t){
  t=resolveTy(t); if(!t) return 0;
  switch(t->kind){
   case TY_VAR: return t->var==v;
   case TY_PROD: case TY_SUM: case TY_ARROW: return tyOccurs(v,t->a)||tyOccurs(v,t->b);
   case TY_PATH: return tyOccurs(v,t->a)||tyOccurs(v,t->typeA)||tyOccurs(v,t->typeB);
   case TY_PI: { Ty *bt=resolveTy(t->binderTy); if(bt&&bt->kind==TY_VAR&&bt->var==v) return 1; return tyOccurs(v,t->body); }
   case TY_BITS: return 0; /* nat vars are a different sort */
   default: return 0;
  }
}
static int unifyTy(Ty *a,Ty *b);
static int unifyTyInner(Ty *a,Ty *b){
  if(!a||!b) return a==b;
  a=resolveTy(a); b=resolveTy(b);
  if(!a||!b) return a==b;
  if(a==b) return 1;
  if(a->kind==TY_VAR&&b->kind==TY_VAR&&a->var==b->var) return 1;
  if(a->kind==TY_VAR){
    if(g_defEq) return 0;
    if(b->kind==TY_VAR&&!b->var->rigid&&!b->var->link){ if(tyOccurs(b->var,a)) return 0; b->var->link=a; return 1; }
    if(!a->var->rigid&&!a->var->link){ if(tyOccurs(a->var,b)) return 0; a->var->link=b; return 1; }
    return 0;
  }
  if(b->kind==TY_VAR){
    if(g_defEq) return 0;
    if(!b->var->rigid&&!b->var->link){ if(tyOccurs(b->var,a)) return 0; b->var->link=a; return 1; }
    return 0;
  }
  if(a->kind!=b->kind) return 0;
  switch(a->kind){
   case TY_UNIT: case TY_EMPTY: case TY_INTERVAL: case TY_NATSORT: case TY_TAGSORT: case TY_UNIVERSE: return 1;
   case TY_TERM: return coreTermsEqual(a->term,b->term);
   case TY_EL:
     if(a->term||b->term) return coreTermsEqual(a->term,b->term);
     return a->elName&&b->elName&&strcmp(a->elName,b->elName)==0;
   case TY_PROD: case TY_SUM: case TY_ARROW: return unifyTyInner(a->a,b->a)&&unifyTyInner(a->b,b->b);
   case TY_PATH: {
     if(!unifyTyInner(a->a,b->a)) return 0;
     int au=isUniversePath(a), bu=isUniversePath(b);
     if(au!=bu) return 0;
     if(au){
       int ac=(a->typeA!=NULL)||(a->typeB!=NULL), bc=(b->typeA!=NULL)||(b->typeB!=NULL);
       if(ac&&bc){
         if(!a->typeA||!a->typeB||!b->typeA||!b->typeB) return 0;
         return unifyTyInner(a->typeA,b->typeA)&&unifyTyInner(a->typeB,b->typeB);
       }
       /* An entirely open Path U is the legacy unspecified-endpoint form. */
       return !(ac!=bc);
     }
     int ac=(a->term!=NULL)||(a->termB!=NULL), bc=(b->term!=NULL)||(b->termB!=NULL);
     if(ac&&bc){
       if(!a->term||!a->termB||!b->term||!b->termB) return 0;
       return coreTermsEqual(a->term,b->term)&&coreTermsEqual(a->termB,b->termB);
     }
     return !(ac!=bc);
   }
   case TY_BITS: return unifyNat(a->nat,b->nat);
   case TY_INLET: case TY_OUTLET: return unifyTag(a->tag,b->tag);
   case TY_PI: {
     if(!unifyTyInner(a->binderTy,b->binderTy)) return 0;
     CloneCtx c; memset(&c,0,sizeof c); c.piRigid=1;
     if(b->piNat&&a->piNat) mapPut(&c.nat,b->piNat,a->piNat);
     if(b->piTag&&a->piTag) mapPut(&c.tag,b->piTag,a->piTag);
     Ty *ba=resolveTy(a->binderTy), *bb=resolveTy(b->binderTy);
     if(ba&&bb&&ba->kind==TY_VAR&&bb->kind==TY_VAR) mapPut(&c.ty,bb->var,ba->var);
     Ty *bbody=cloneTy(&c,b->body);
     return unifyTyInner(a->body,bbody);
   }
   default: return 0;
  }
}
static int unifyTy(Ty *a,Ty *b){ return unifyTyInner(a,b); }
static int typesDefEq(Ty *a,Ty *b){
  int saved=g_defEq; g_defEq=1;
  int ok=unifyTyInner(a,b);
  g_defEq=saved;
  return ok;
}

/* A read-only unification query for choosing between a morphism and a
   closed value reading of a name.  All variables are cloned first: trying
   unification directly would otherwise change the shared elaboration state. */
static void queryMapNat(NatExpr *e,CloneCtx *c){
  if(!e) return;
  if(e->kind==NK_VAR){
    if(e->var->link){ queryMapNat(e->var->link,c); return; }
    if(!mapGet(&c->nat,e->var)) mapPut(&c->nat,e->var,newNatVar(e->var->name,e->var->rigid));
    return;
  }
  queryMapNat(e->a,c); queryMapNat(e->b,c);
}
static void queryMapTag(TagExpr *e,CloneCtx *c){
  if(!e) return;
  if(e->kind==TK_TAGVAR){
    if(e->var->link){ queryMapTag(e->var->link,c); return; }
    if(!mapGet(&c->tag,e->var)) mapPut(&c->tag,e->var,newTagVar(e->var->name,e->var->rigid));
    return;
  }
}
static void queryMapType(Ty *t,CloneCtx *c){
  if(!t) return;
  if(t->kind==TY_VAR){
    if(t->var->link){ queryMapType(t->var->link,c); return; }
    if(!mapGet(&c->ty,t->var)) mapPut(&c->ty,t->var,newTyVar(t->var->name,t->var->rigid));
    return;
  }
  switch(t->kind){
   case TY_PROD: case TY_SUM: case TY_ARROW:
     queryMapType(t->a,c); queryMapType(t->b,c); break;
   case TY_PATH:
     queryMapType(t->a,c); queryMapType(t->typeA,c); queryMapType(t->typeB,c); break;
   case TY_TERM: case TY_EL: break;
   case TY_PI:
     queryMapType(t->binderTy,c); queryMapType(t->body,c);
     if(t->piNat) queryMapNat(mkNatVarE(t->piNat),c);
     if(t->piTag) queryMapTag(mkTagVarE(t->piTag),c);
     break;
   case TY_BITS: queryMapNat(t->nat,c); break;
   case TY_INLET: case TY_OUTLET: queryMapTag(t->tag,c); break;
   default: break;
  }
}
static int morphNamePossible(Ty *Tr,Ty *ctx,Ty *hint){
  CloneCtx c; memset(&c,0,sizeof c); c.piRigid=1;
  queryMapType(Tr,&c); queryMapType(ctx,&c); queryMapType(hint,&c);
  Ty *t=cloneTy(&c,Tr), *d=cloneTy(&c,ctx), *h=cloneTy(&c,hint);
  if(!t||!d) return 0;
  int ok=unifyTyInner(t->a,d);
  if(ok&&hint) ok=unifyTyInner(t->b,h);
  return ok;
}

/* --- type pretty printing (for errors) --- */
static void prettyNat(StrBuf *b,NatExpr *e){
  if(!e){ sb_adds(b,"0"); return; }
  if(e->kind==NK_LIT) sb_addf(b,"%lld",e->lit);
  else if(e->kind==NK_VAR){ NatVar *v=e->var; while(v->link&&v->link->kind==NK_VAR) v=v->link->var; if(v->link) prettyNat(b,v->link); else sb_adds(b,v->name&&v->name[0]?v->name:"?"); }
  else if(e->kind==NK_ADD){ prettyNat(b,e->a); sb_adds(b," + "); prettyNat(b,e->b); }
  else { prettyNat(b,e->a); sb_adds(b," * "); prettyNat(b,e->b); }
}
static void prettyTy(StrBuf *b,Ty *t){ 
  t=resolveTy(t); if(!t){ sb_adds(b,"?"); return; }
  switch(t->kind){
   case TY_VAR: sb_adds(b,t->var->name&&t->var->name[0]?t->var->name:"?"); return;
   case TY_UNIT: sb_adds(b,"1"); return;
   case TY_EMPTY: sb_adds(b,"0"); return;
   case TY_INTERVAL: sb_adds(b,"I"); return;
   case TY_NATSORT: sb_adds(b,"nat"); return;
   case TY_TAGSORT: sb_adds(b,"tag"); return;
   case TY_UNIVERSE: sb_adds(b,"U"); return;
   case TY_TERM: sb_adds(b,"term("); prettyCore(b,t->term); sb_adds(b,")"); return;
   case TY_EL:
     if(t->term){ sb_adds(b,"El("); prettyCore(b,t->term); sb_adds(b,")"); }
     else { sb_adds(b,"El["); sb_adds(b,t->elName?t->elName:"?"); sb_adds(b,"]"); }
     return;
   case TY_PROD: sb_adds(b,"("); prettyTy(b,t->a); sb_adds(b," * "); prettyTy(b,t->b); sb_adds(b,")"); return;
   case TY_SUM: sb_adds(b,"("); prettyTy(b,t->a); sb_adds(b," + "); prettyTy(b,t->b); sb_adds(b,")"); return;
   case TY_ARROW: sb_adds(b,"("); prettyTy(b,t->a); sb_adds(b," -> "); prettyTy(b,t->b); sb_adds(b,")"); return;
   case TY_BITS: sb_adds(b,"bits["); prettyNat(b,t->nat); sb_adds(b,"]"); return;
   case TY_INLET: case TY_OUTLET: {
     sb_adds(b,t->kind==TY_INLET?"inlet[":"outlet[");
     TagExpr *e=resolveTag(t->tag);
     if(e&&e->kind==TK_LITTAG) sb_adds(b,e->lit); else if(e&&e->var) sb_adds(b,e->var->name);
     sb_adds(b,"]"); return; }
   case TY_PATH:
     sb_adds(b,"Path "); prettyTy(b,t->a);
     if(t->typeA){ sb_adds(b," "); prettyTy(b,t->typeA); }
     if(t->typeB){ sb_adds(b," "); prettyTy(b,t->typeB); }
     if(t->term){ sb_adds(b," "); prettyCore(b,t->term); }
     if(t->termB){ sb_adds(b," "); prettyCore(b,t->termB); }
     return;
   case TY_PI: sb_adds(b,"(pi) "); prettyTy(b,t->body); return;
  }
}
static char *tyToString(Ty *t){ StrBuf b; sb_init(&b); prettyTy(&b,t); return b.s; }
static int shareableTy(Ty *t){
  t=resolveTy(t); if(!t) return 1;
  switch(t->kind){
   case TY_UNIT: case TY_EMPTY: case TY_INTERVAL: case TY_BITS: case TY_NATSORT: case TY_TAGSORT: case TY_UNIVERSE: case TY_VAR: case TY_TERM: case TY_EL: return 1;
   case TY_INLET: case TY_OUTLET: return 0;
   case TY_PROD: case TY_SUM: return shareableTy(t->a)&&shareableTy(t->b);
   case TY_PATH: return shareableTy(t->a);
   case TY_ARROW: return 1; /* a closure value itself is duplicable code */
   case TY_PI: return shareableTy(t->body);
   default: return 1;
  }
}

/* ------------------------------------------------------------- surface AST */
enum { SA_NAME, SA_LAM, SA_APP, SA_PAIR, SA_CASE, SA_COMP, SA_LIT, SA_ASM, SA_BITSCONST, SA_MIXFIX, SA_PATHLAM, SA_TYPE, SA_INEG, SA_IAND, SA_IOR };
typedef struct Pattern Pattern;
struct Pattern { int isPair; char *name; Pattern *l,*r; };
typedef struct Expr Expr;
struct Expr {
  int kind; int line,col;
  char *name;          /* SA_NAME */
  Pattern *pat;        /* SA_LAM */
  Expr *a,*b;          /* app/pair/case/comp children; lam body in a */
  Expr **args; int nargs; /* SA_MIXFIX: hole subterms in order (name = pattern) */
  char *tag; char *raw; size_t rawlen; /* SA_LIT */
  char *asmText;       /* SA_ASM */
  long long bitsN; unsigned long long bitsW; /* SA_BITSCONST */
  Ty *litType;         /* set on elaborated literal roots */
  Ty *resTy; Ty *ctxTy; int mode; int symIdx; /* combinatory checker annotations */
  Ty *typeValue;       /* SA_TYPE: the type denoted by this expression */
  struct TypeAST *typeAst;
  int binderId;        /* bound surface variable (for path abstraction) */
  int pathApp;         /* SA_COMP written with @ rather than ∘ */
};
static Expr *mkExpr(int kind,int line,int col){ Expr *e=xmalloc(sizeof *e); memset(e,0,sizeof *e); e->kind=kind; e->line=line; e->col=col; e->symIdx=-1; e->binderId=-1; return e; }
static Expr *mkNameE(const char *n,int line,int col){ Expr *e=mkExpr(SA_NAME,line,col); e->name=xstrdup(n); return e; }
static Expr *mkBinE(int kind,Expr *a,Expr *b,int line,int col){ Expr *e=mkExpr(kind,line,col); e->a=a; e->b=b; return e; }
static Expr *mkMixE(const char *pat,Expr **args,int nargs,int line,int col){ Expr *e=mkExpr(SA_MIXFIX,line,col); e->name=xstrdup(pat); e->args=args; e->nargs=nargs; return e; }
static Expr *cloneExpr(Expr *e){
  if(!e) return NULL;
  Expr *r=mkExpr(e->kind,e->line,e->col); *r=*e;
  if(e->name) r->name=xstrdup(e->name);
  if(e->tag) r->tag=xstrdup(e->tag);
  if(e->raw) r->raw=xstrndup2(e->raw,e->rawlen);
  if(e->asmText) r->asmText=xstrdup(e->asmText);
  r->a=cloneExpr(e->a); r->b=cloneExpr(e->b);
  if(e->nargs>0){
    r->args=xmalloc(sizeof(Expr*)*(size_t)e->nargs);
    for(int i=0;i<e->nargs;i++) r->args[i]=cloneExpr(e->args[i]);
  }
  return r;
}

/* type AST */
enum { TA_VAR, TA_UNIT, TA_EMPTY, TA_INTERVAL, TA_PROD, TA_SUM, TA_ARROW, TA_BITS,
       TA_INLET, TA_OUTLET, TA_PATH, TA_PI, TA_HOLE, TA_SORT, TA_EL, TA_UNIVERSE };
enum { NKAST_LIT, NKAST_VAR, NKAST_ADD, NKAST_MUL };
typedef struct NatAST NatAST;
struct NatAST { int kind; long long lit; char *name; NatAST *a,*b; };
typedef struct TypeAST TypeAST;
struct TypeAST {
  int kind; char *name; TypeAST *a,*b; NatAST *nat; char *tag;
  char *binderName; TypeAST *binderTy; int binderSort; /* 1 nat 2 tag 3 I, 0 type */
  Expr *index,*indexB; /* term indices for El and endpoints for Path */
  TypeAST *typeIndex,*typeIndexB; /* Path U A B */
  int pathUniverse;
};
static TypeAST *mkTAST(int kind){ TypeAST *t=xmalloc(sizeof *t); memset(t,0,sizeof *t); t->kind=kind; return t; }
static NatAST *mkNatAST(int kind){ NatAST *t=xmalloc(sizeof *t); memset(t,0,sizeof *t); t->kind=kind; return t; }

/* program layers */
typedef struct { char *name; TypeAST *type; Expr *body; int line,col; const char *file; } RawDef; /* body NULL = declaration */
enum { IMP_PROTECTING, IMP_EXTENDING, IMP_INCLUDING };
typedef struct { int mode; char *name; int line, col; const char *file; } TheoryImport;
typedef struct { char *name; RawDef *defs; int n,cap; TheoryImport *imports; int nImports,capImports; int line; const char *file; } TheoryLayer;
typedef struct { char *name; char *arch; RawDef *defs; int n,cap; int line; } ImplLayer;
typedef struct { char *tag; TypeAST *type; RawDef *defs; int n,cap; int line,embedded; } ElabLayer;
typedef struct { char *arch; char *text; int line; } AsmBlockLayer;
typedef struct { char *name; TypeAST *type; int line,col; } TypeAlias;
static TheoryLayer *g_theories=NULL; static int g_nTheories=0,g_capTheories=0;
static ImplLayer *g_impls=NULL; static int g_nImpls=0,g_capImpls=0;
static ElabLayer *g_elabs=NULL; static int g_nElabs=0,g_capElabs=0;
static AsmBlockLayer *g_headers=NULL; static int g_nHeaders=0,g_capHeaders=0;
static AsmBlockLayer *g_footers=NULL; static int g_nFooters=0,g_capFooters=0;
static TypeAlias *g_aliases=NULL; static int g_nAliases=0,g_capAliases=0;
static Expr *g_mainExpr=NULL; static int g_mainLine=0,g_mainCol=0; static int g_nMains=0;
static const char *g_mainFile=NULL;
static char *g_arch="x86_64";

#define PUSH(arr,n,cap,item) do{ if((n)>=(cap)){(cap)=(cap)?(cap)*2:8; (arr)=xrealloc((arr),(cap)*sizeof *(arr));} (arr)[(n)++]=(item); }while(0)

/* --------------------------------------------------- scannerless parser
 * There is no lexer and no token stream: every parsing function works
 * directly on the source characters, skipping whitespace and comments
 * itself where the grammar allows them.  Backtracking (lookahead and
 * mixfix matching) is done by saving and restoring the character
 * cursor.  Newlines are significant at bracket depth 0 (they terminate
 * a definition and stop juxtaposition); inside brackets (g_depth > 0)
 * they are plain whitespace.
 *
 * Combinator names are mixfix patterns: literal chunks made of
 * arbitrary symbols, separated by holes written '_':
 *     _+_      [_]      #myfn_      plainname
 * A declaration  PATTERN : type = body;  registers the pattern before
 * the body is parsed; at use sites the pattern is matched literally
 * (whitespace may surround chunks; each hole parses a full chain that
 * stops before the chunk which follows it).  A pattern whose first
 * element is a hole acts as an infix/postfix operator in a chain; a
 * pattern starting with a chunk acts as a prefix/wrapped form in a
 * factor.  A chain is one right-associative sequence of @/∘,
 * juxtaposition and mixfix operators (APL-style: no precedence, the
 * rightmost operator applies first).  A hole is a maximal run of '_'
 * not flanked by identifier characters on both sides, so plain names
 * like my_func stay intact.  Structural forms win over colliding
 * patterns: '(' grouping, '<f, g>' pairing, '[f, g]' case (a '[' form
 * without a comma falls back to mixfix matching, so [_] works), and
 * TAG|raw| literals. */
static const char *g_scSrc=NULL; static size_t g_scLen=0,g_scPos=0;
static int g_scLine=1,g_scCol=1;
static int g_depth=0;
static int g_parseEmbedded=0;
typedef struct { size_t pos; int line,col,depth; } ScSave;
static Expr *parseChain(void);
static Expr *parseFactor(void);
static Expr *parseExpr(void);
static TypeAST *parseType(void);
static unsigned char scAt(size_t off){ size_t p=g_scPos+off; return p<g_scLen?(unsigned char)g_scSrc[p]:0; }
static unsigned char scCur(void){ return scAt(0); }
static void scAdv(void){
  if(g_scPos>=g_scLen) return;
  unsigned char c=(unsigned char)g_scSrc[g_scPos++];
  if(c=='\n'){ g_scLine++; g_scCol=1; } else g_scCol++;
}
static ScSave scSave(void){ ScSave s; s.pos=g_scPos; s.line=g_scLine; s.col=g_scCol; s.depth=g_depth; return s; }
static void scRestore(ScSave s){ g_scPos=s.pos; g_scLine=s.line; g_scCol=s.col; g_depth=s.depth; }
static const char **g_stops=NULL; static int g_nStops=0,g_capStops=0;
static void scInit(const char *src,size_t len,const char *filename){
  g_scSrc=src; g_scLen=len; g_scPos=0; g_scLine=1; g_scCol=1; g_depth=0; g_nStops=0;
  g_filename=filename;
}
static int scCommentStart(void){
  unsigned char c=scCur();
  if(c=='-'&&scAt(1)=='-'&&scAt(2)!='>') return 1;
  if(c==0xE2&&scAt(1)==0x8D&&scAt(2)==0x9D) return 1; /* APL diamond comment */
  return 0;
}
static void scSkipComment(void){ while(scCur()&&scCur()!='\n') scAdv(); }
static void scSkipWsInner(int all){
  for(;;){
    unsigned char c=scCur();
    if(c==' '||c=='\t'||c=='\r'){ scAdv(); continue; }
    if(c=='\n'&&(all||g_depth>0)){ scAdv(); continue; }
    if(scCommentStart()){ scSkipComment(); continue; }
    break;
  }
}
static void scSkipWs(void){ scSkipWsInner(0); }     /* newline only inside brackets */
static void scSkipWsAll(void){ scSkipWsInner(1); }  /* any whitespace            */
static int scIsIdentByte(unsigned char c){ return isalnum(c)||c=='_'; }
static int scIsIdentStart(unsigned char c){ return isalpha(c)||c=='_'; }
static int scIsIdentChar(unsigned char c){ return isalnum(c)||c=='_'; }
/* stop chunks: while parsing a mixfix hole, a chain must stop before
   the literal chunk that follows the hole in the pattern. */
static int scPushStop(const char *s){
  if(!s||!*s) return 0;
  PUSH(g_stops,g_nStops,g_capStops,s);
  return 1;
}
static void scPopStop(void){ if(g_nStops>0) g_nStops--; }
static int scMatchChunkAt(const char *chunk){
  size_t len=strlen(chunk);
  for(size_t i=0;i<len;i++) if(scAt(i)!=(unsigned char)chunk[i]) return 0;
  /* a chunk ending in an identifier char must not be glued to another
     identifier char (that would be one longer name) */
  if(len>0&&scIsIdentByte((unsigned char)chunk[len-1])&&scIsIdentByte(scAt(len))) return 0;
  return 1;
}
static int scAtStop(void){
  for(int i=0;i<g_nStops;i++) if(scMatchChunkAt(g_stops[i])) return 1;
  return 0;
}
static const char *scDescribe(void){
  static char buf[96];
  unsigned char c=scCur();
  if(!c) return "<eof>";
  if(c=='\n') return "<newline>";
  if(scIsIdentStart(c)){
    ScSave s=scSave(); size_t st=g_scPos;
    while(scIsIdentChar(scCur())) scAdv();
    char *t=xstrndup2(g_scSrc+st,g_scPos-st);
    snprintf(buf,sizeof buf,"'%s'",t); scRestore(s); return buf;
  }
  if(isdigit(c)){
    ScSave s=scSave(); size_t st=g_scPos; while(isdigit(scCur())) scAdv();
    char *t=xstrndup2(g_scSrc+st,g_scPos-st);
    snprintf(buf,sizeof buf,"'%s'",t); scRestore(s); return buf;
  }
  snprintf(buf,sizeof buf,"'%c'",c); return buf;
}
static int scEatChar(char c){ if(scCur()==(unsigned char)c){ scAdv(); return 1; } return 0; }
static void scExpectChar(char c,const char *what){
  if(!scEatChar(c)) DIE(g_scLine,g_scCol,"expected %s, found %s",what,scDescribe());
}
static char *scReadIdentRun(void){
  size_t st=g_scPos;
  for(;;){
    unsigned char c=scCur();
    if(scIsIdentChar(c)){ scAdv(); continue; }
    if(c=='-'&&scIsIdentChar(scAt(1))){ scAdv(); continue; }
    break;
  }
  return xstrndup2(g_scSrc+st,g_scPos-st);
}
static char *scReadIdentEx(const char *what){
  if(!scIsIdentStart(scCur())) DIE(g_scLine,g_scCol,"expected %s, found %s",what,scDescribe());
  return scReadIdentRun();
}
static int scIdentAhead(const char *kw){
  ScSave s=scSave(); char *r=scReadIdentRun(); int eq=(strcmp(r,kw)==0); scRestore(s); return eq;
}
static const char *scLayerKwList[]={"theory","impl","elaborate","header","footer","main",NULL};
static int scLayerKwAhead(void){
  for(int i=0;scLayerKwList[i];i++) if(scIdentAhead(scLayerKwList[i])) return 1;
  return 0;
}
static int scReservedName(const char *r){
  const char *rsv[]={"theory","impl","elaborate","header","footer","main","is","for","of","type",NULL};
  for(int i=0;rsv[i];i++) if(strcmp(r,rsv[i])==0) return 1;
  return 0;
}
static long long scReadNum(void){
  size_t st=g_scPos; while(isdigit(scCur())) scAdv();
  char *t=xstrndup2(g_scSrc+st,g_scPos-st);
  return strtoll(t,NULL,10);
}
static int scArrowAhead(void){ return scCur()=='-'&&scAt(1)=='>'; }
static int scEatArrow(void){ if(!scArrowAhead()) return 0; scAdv(); scAdv(); return 1; }
static int scTimesAhead(void){ return scCur()=='*'||(scCur()==0xC3&&scAt(1)==0x97); }
static int scEatTimes(void){
  if(scCur()=='*'){ scAdv(); return 1; }
  if(scCur()==0xC3&&scAt(1)==0x97){ scAdv(); scAdv(); return 1; }
  return 0;
}
static int scCompAhead(void){ return scCur()=='@'||(scCur()==0xE2&&scAt(1)==0x88&&scAt(2)==0x98); }
static void scEatComp(void){ if(scCur()=='@') scAdv(); else { scAdv(); scAdv(); scAdv(); } }
/* symbol characters that may start (or form) a plain symbol name */
static int scIsSymChar(unsigned char c){
  if(!c||isspace(c)) return 0;
  if(isalnum(c)||c=='_') return 0;
  switch(c){
   case '(': case ')': case '<': case '>': case '[': case ']':
   case ',': case ';': case '|': case ':': case '=': return 0;
  }
  return 1;
}
static int scFactorStart(void){
  unsigned char c=scCur();
  if(!c) return 0;
  if(c=='('||c=='<'||c=='[') return 1;
  if(scIsIdentStart(c)){
    ScSave s=scSave(); char *r=scReadIdentRun(); int rsv=scReservedName(r); scRestore(s);
    return !rsv;
  }
  if(scIsSymChar(c)) return 1;
  return 0;
}

/* ---------------------------------------------------------- mixfix names */
typedef struct { char *pat; char **chunks; int nchunks; int nholes; int litlen; } MixPat;
static MixPat *g_mixPats=NULL; static int g_nMixPats=0,g_capMixPats=0;
static void scSplitPattern(const char *pat,MixPat *mp){
  size_t len=strlen(pat);
  mp->chunks=xmalloc((len+2)*sizeof(char*)); mp->nchunks=0; mp->nholes=0; mp->litlen=0;
  size_t i=0,cs=0;
  for(;;){
    while(i<len){
      if(pat[i]=='_'){
        size_t j=i; while(j<len&&pat[j]=='_') j++;
        int prevIdent=(i>0)&&(isalnum((unsigned char)pat[i-1])||pat[i-1]=='_');
        int nextIdent=(j<len)&&isalnum((unsigned char)pat[j]);
        if(prevIdent&&nextIdent){ i=j; continue; } /* underscore inside a plain name */
        break;                                       /* a hole starts at i */
      }
      i++;
    }
    mp->chunks[mp->nchunks++]=xstrndup2(pat+cs,i-cs);
    mp->litlen+=(int)(i-cs);
    if(i>=len) break;
    while(i<len&&pat[i]=='_') i++;                   /* skip the hole run */
    mp->nholes++;
    cs=i;
  }
}
static void scRegisterPattern(const char *pat){
  for(int i=0;i<g_nMixPats;i++) if(strcmp(g_mixPats[i].pat,pat)==0) return;
  MixPat mp; memset(&mp,0,sizeof mp); mp.pat=xstrdup(pat);
  scSplitPattern(pat,&mp);
  if(mp.nholes==0) return; /* plain name: parsed directly, no matching needed */
  int hasChunk=0;
  for(int i=0;i<mp.nchunks;i++) if(mp.chunks[i][0]) hasChunk=1;
  if(!hasChunk) DIE(g_scLine,g_scCol,"mixfix pattern '%s' needs at least one literal chunk",pat);
  /* keep descending literal length: the most specific patterns match first */
  int at=g_nMixPats;
  while(at>0&&g_mixPats[at-1].litlen<mp.litlen) at--;
  if(g_nMixPats>=g_capMixPats){
    g_capMixPats=g_capMixPats?g_capMixPats*2:16;
    g_mixPats=xrealloc(g_mixPats,g_capMixPats*sizeof(MixPat));
  }
  memmove(&g_mixPats[at+1],&g_mixPats[at],(size_t)(g_nMixPats-at)*sizeof(MixPat));
  g_mixPats[at]=mp; g_nMixPats++;
}
static void scConsumeChunk(const char *chunk){ size_t l=strlen(chunk); for(size_t i=0;i<l;i++) scAdv(); }
/* Try a prefix/wrapped mixfix pattern (first element is a chunk) at the
   cursor.  On success returns the SA_MIXFIX node; on failure NULL with
   the cursor restored. */
static Expr *scTryMixfixPrefix(MixPat *mp){
  int line=g_scLine,col=g_scCol;
  ScSave sv=scSave();
  if(!scMatchChunkAt(mp->chunks[0])){ scRestore(sv); return NULL; }
  scConsumeChunk(mp->chunks[0]);
  Expr **args=NULL; int na=0,cap=0;
  for(int h=0;h<mp->nholes;h++){
    int pushed=scPushStop(mp->chunks[h+1]);
    Expr *a=parseChain();
    if(pushed) scPopStop();
    PUSH(args,na,cap,a);
    const char *nc=mp->chunks[h+1];
    if(nc[0]){
      scSkipWs();
      if(!scMatchChunkAt(nc)){ scRestore(sv); return NULL; }
      scConsumeChunk(nc);
    }
  }
  return mkMixE(mp->pat,args,na,line,col);
}
/* Try to extend the chain `left` by an infix/postfix mixfix pattern
   (first element is a hole).  The cursor is just past skipped
   whitespace.  On success *out is the combined node and *restChain
   tells whether the pattern ends in a hole (its last hole's chain has
   consumed the rest of the current chain). */
static int scTryMixfixInfix(Expr *left,Expr **out,int *restChain){
  for(int pi=0;pi<g_nMixPats;pi++){
    MixPat *mp=&g_mixPats[pi];
    if(mp->chunks[0][0]) continue;
    ScSave sv=scSave();
    const char *nc=mp->chunks[1];
    if(nc[0]){
      if(!scMatchChunkAt(nc)){ scRestore(sv); continue; }
      scConsumeChunk(nc);
    }
    Expr **args=NULL; int na=0,cap=0;
    PUSH(args,na,cap,left); /* first hole = the chain so far */
    int ok=1;
    for(int h=1;h<mp->nholes;h++){
      int pushed=scPushStop(mp->chunks[h+1]);
      Expr *a=parseChain();
      if(pushed) scPopStop();
      PUSH(args,na,cap,a);
      const char *nxt=mp->chunks[h+1];
      if(nxt[0]){
        scSkipWs();
        if(!scMatchChunkAt(nxt)){ ok=0; break; }
        scConsumeChunk(nxt);
      }
    }
    if(!ok){ scRestore(sv); continue; }
    *out=mkMixE(mp->pat,args,na,left->line,left->col);
    *restChain=(mp->chunks[mp->nchunks-1][0]==0);
    return 1;
  }
  return 0;
}

/* ------------------------------------------------------------- nat sizes */
static NatAST *parseNat(void);
static NatAST *parseNatAtom(void){
  scSkipWs();
  unsigned char c=scCur();
  if(isdigit(c)){ NatAST *n=mkNatAST(NKAST_LIT); n->lit=scReadNum(); return n; }
  if(c=='%'){
    scAdv(); scSkipWs();
    char *id=scReadIdentEx("size variable after '%'");
    NatAST *n=mkNatAST(NKAST_VAR);
    size_t l=strlen(id); char *nm=xmalloc(l+2); nm[0]='%'; strcpy(nm+1,id); n->name=nm;
    return n;
  }
  if(scIsIdentStart(c)){ NatAST *n=mkNatAST(NKAST_VAR); n->name=scReadIdentRun(); return n; }
  if(c=='('){
    scAdv(); g_depth++; scSkipWs();
    NatAST *n=parseNat(); scSkipWs(); g_depth--;
    scExpectChar(')',"')' in size");
    return n;
  }
  DIE(g_scLine,g_scCol,"expected size expression, found %s",scDescribe());
  return NULL;
}
static NatAST *parseNatMul(void){
  NatAST *l=parseNatAtom();
  for(;;){
    scSkipWs();
    if(!scTimesAhead()) break;
    scEatTimes(); scSkipWs();
    NatAST *r=parseNatAtom();
    NatAST *n=mkNatAST(NKAST_MUL); n->a=l; n->b=r; l=n;
  }
  return l;
}
static NatAST *parseNat(void){
  NatAST *l=parseNatMul();
  for(;;){
    scSkipWs();
    if(scCur()!='+') break;
    scAdv(); scSkipWs();
    NatAST *r=parseNatMul();
    NatAST *n=mkNatAST(NKAST_ADD); n->a=l; n->b=r; l=n;
  }
  return l;
}

/* ------------------------------------------------------------------ types */
static char *parseTagName(void){
  unsigned char c=scCur();
  if(scIsIdentStart(c)) return scReadIdentRun();
  if(isdigit(c)){ size_t st=g_scPos; while(isdigit(scCur())) scAdv(); return xstrndup2(g_scSrc+st,g_scPos-st); }
  DIE(g_scLine,g_scCol,"expected tag name, found %s",scDescribe());
  return NULL;
}
/* A path endpoint is a term, not a type.  Parse one factor at a time so
   that `Path A a b` means two endpoints rather than the composition `a b`.
   Parentheses allow a full point-free term as an endpoint. */
static int scTermEndpointAhead(void){
  ScSave sv=scSave(); scSkipWs();
  unsigned char c=scCur();
  int start=scIsIdentStart(c)||c=='('||c=='<'||c=='[';
  int ok=start&&scFactorStart()&&!scArrowAhead()&&c!='='&&c!=';'&&c!='\n';
  scRestore(sv); return ok;
}
static TypeAST *parseTypeAtom(void){
  scSkipWs();
  int line=g_scLine,col=g_scCol;
  unsigned char c=scCur();
  if(isdigit(c)){
    long long v=scReadNum();
    if(v==1) return mkTAST(TA_UNIT);
    if(v==0) return mkTAST(TA_EMPTY);
    DIE(line,col,"expected type, found number %lld (only 0 and 1 are types)",v);
  }
  if(c=='('){
    scAdv(); g_depth++; scSkipWs();
    TypeAST *in=parseType(); scSkipWs(); g_depth--;
    scExpectChar(')',"')'");
    return in;
  }
  if(c=='%'){
    scAdv(); scSkipWs();
    char *id=scReadIdentEx("'t' after '%'");
    if(strcmp(id,"t")!=0) DIE(line,col,"expected %%t");
    return mkTAST(TA_HOLE);
  }
  if(scIsIdentStart(c)){
    char *id=scReadIdentRun();
    if(strcmp(id,"bits")==0||strcmp(id,"inlet")==0||strcmp(id,"outlet")==0){
      ScSave sv=scSave(); scSkipWs();
      if(scCur()=='['){
        scAdv(); g_depth++; scSkipWs();
        TypeAST *r=NULL;
        if(strcmp(id,"bits")==0){ r=mkTAST(TA_BITS); r->nat=parseNat(); }
        else { r=mkTAST(id[0]=='i'?TA_INLET:TA_OUTLET); r->tag=parseTagName(); }
        scSkipWs(); g_depth--;
        scExpectChar(']',"']' after bits size");
        return r;
      }
      scRestore(sv);
    }
    if(strcmp(id,"Path")==0||strcmp(id,"PathP")==0){
      TypeAST *r=mkTAST(TA_PATH);
      ScSave carrierSv=scSave(); scSkipWs();
      if(scIdentAhead("U")){
        (void)scReadIdentRun(); r->a=mkTAST(TA_UNIVERSE); r->pathUniverse=1;
        if(scTermEndpointAhead()){
          r->typeIndex=parseTypeAtom();
          if(!scTermEndpointAhead()) DIE(g_scLine,g_scCol,"Path U needs both type endpoints (Path U A B)");
          r->typeIndexB=parseTypeAtom();
        }
        return r;
      }
      scRestore(carrierSv);
      r->a=parseTypeAtom();
      if(scTermEndpointAhead()){
        r->index=parseFactor();
        if(!scTermEndpointAhead()) DIE(g_scLine,g_scCol,"Path needs both endpoints (Path A a b)");
        r->indexB=parseFactor();
      }
      return r;
    }
    if(strcmp(id,"El")==0){
      TypeAST *r=mkTAST(TA_EL); scSkipWs();
      if(scCur()=='('){
        scAdv(); g_depth++; scSkipWs();
        r->index=parseChain(); scSkipWs(); g_depth--;
        scExpectChar(')',"')' after El term index");
      } else {
        if(!scIsIdentStart(scCur())) DIE(g_scLine,g_scCol,"expected term after El");
        r->name=scReadIdentRun(); /* backwards-compatible El N spelling */
      }
      return r;
    }
    if(strcmp(id,"I")==0) return mkTAST(TA_INTERVAL);
    if(strcmp(id,"U")==0) return mkTAST(TA_UNIVERSE);
    TypeAST *r=mkTAST(TA_VAR); r->name=id; return r;
  }
  DIE(line,col,"expected type, found %s",scDescribe());
  return NULL;
}
static TypeAST *parseTypeProd(void){
  TypeAST *l=parseTypeAtom();
  scSkipWs();
  if(scTimesAhead()){
    scEatTimes(); scSkipWs();
    TypeAST *r=parseTypeProd();
    TypeAST *n=mkTAST(TA_PROD); n->a=l; n->b=r; return n;
  }
  return l;
}
static TypeAST *parseTypeSum(void){
  TypeAST *l=parseTypeProd();
  for(;;){
    scSkipWs();
    if(scCur()!='+') break;
    scAdv(); scSkipWs();
    TypeAST *r=parseTypeProd();
    TypeAST *n=mkTAST(TA_SUM); n->a=l; n->b=r; l=n;
  }
  return l;
}
static int scPiBinderAhead(void){
  ScSave s=scSave(); scSkipWs();
  int ok=0;
  if(scCur()=='('){
    scAdv(); scSkipWs();
    if(scIsIdentStart(scCur())){ (void)scReadIdentRun(); scSkipWs(); ok=(scCur()==':'); }
  }
  scRestore(s);
  return ok;
}
/* after ':' of a binder: sorts 'nat'/'tag' (forall) resp. 'nat'/'tag'/'I'
   (pi) are recognised by what follows them; returns the sort or 0. */
static int scBinderSort(int allowRParen,int allowDot){
  const char *kws[3]={"nat","tag","I"};
  for(int i=0;i<3;i++){
    if(!scIdentAhead(kws[i])) continue;
    ScSave sv=scSave(); (void)scReadIdentRun(); scSkipWs();
    int ok=(allowRParen&&scCur()==')')||(allowDot&&(scCur()=='.'||scArrowAhead()));
    if(ok){ return i==0?1:(i==1?2:3); }
    scRestore(sv);
  }
  return 0;
}
static int scEqAhead(void){
  if(scCur()==0xE2 && scAt(1)==0x89 && scAt(2)==0xA1) return 3;
  if(scCur()=='=' && scAt(1)=='=' && scAt(2)!='=') return 2;
  return 0;
}
static int scEatEq(void){
  int n=scEqAhead(); if(!n) return 0;
  for(int i=0;i<n;i++) scAdv();
  return 1;
}
static TypeAST *parseTypeEq(void){
  /* Support both type equality (A ≡ B / A == B) and term equality with explicit
     carrier (a ≡[T] b / a ==[T] b). */
  ScSave startSv=scSave();
  scSkipWs();
  if(scFactorStart()&&scCur()!='('){
    int line0=g_scLine, col0=g_scCol;
    (void)line0; (void)col0;
    Expr *lhsTerm=parseFactor();
    scSkipWs();
    if(scEqAhead()){
      int line=g_scLine, col=g_scCol;
      scEatEq(); scSkipWs();
      if(scCur()=='['){
        scAdv(); g_depth++; scSkipWs();
        TypeAST *carrier=parseType();
        scSkipWs(); g_depth--;
        scExpectChar(']',"']' after carrier type in '≡[...]'");
        scSkipWs();
        Expr *rhsTerm=parseFactor();
        scSkipWs();
        if(scEqAhead()) DIE(line,col,"equality '≡'/'==' is non-associative; add parentheses");
        TypeAST *n=mkTAST(TA_PATH);
        n->a=carrier;
        n->index=lhsTerm;
        n->indexB=rhsTerm;
        return n;
      }
    }
    scRestore(startSv);
  }
  TypeAST *l=parseTypeSum();
  scSkipWs();
  if(!scEqAhead()) return l;
  int line=g_scLine, col=g_scCol;
  scEatEq(); scSkipWs();
  TypeAST *r=parseTypeSum();
  scSkipWs();
  if(scEqAhead()) DIE(line,col,"type equality '≡'/'==' is non-associative; add parentheses");
  TypeAST *n=mkTAST(TA_PATH);
  n->a=mkTAST(TA_UNIVERSE);
  n->pathUniverse=1;
  n->typeIndex=l;
  n->typeIndexB=r;
  return n;
}
static TypeAST *parsePiOrType(void){
  scSkipWs();
  if(scIdentAhead("forall")){
    (void)scReadIdentRun(); scSkipWs();
    char *nm=scReadIdentEx("binder name after 'forall'");
    scSkipWs(); scExpectChar(':',"':'"); scSkipWs();
    TypeAST *r=mkTAST(TA_PI); r->binderName=nm;
    r->binderSort=scBinderSort(0,1);
    if(!r->binderSort) r->binderTy=parseType();
    scSkipWs();
    if(scCur()=='.') scAdv();
    else if(!scEatArrow()) DIE(g_scLine,g_scCol,"expected '.' or '->' after forall binder");
    r->b=parseType();
    return r;
  }
  if(scPiBinderAhead()){
    scSkipWs(); scExpectChar('(',"'('"); g_depth++; scSkipWs();
    char *nm=scReadIdentEx("binder name");
    scSkipWs(); scExpectChar(':',"':'"); scSkipWs();
    TypeAST *r=mkTAST(TA_PI); r->binderName=nm;
    r->binderSort=scBinderSort(1,0);
    if(!r->binderSort) r->binderTy=parseType();
    scSkipWs(); g_depth--;
    scExpectChar(')',"')' after binder"); scSkipWs();
    if(!scEatArrow()) DIE(g_scLine,g_scCol,"expected '->' after pi binder");
    scSkipWs();
    r->b=parseType();
    return r;
  }
  TypeAST *l=parseTypeEq();
  scSkipWs();
  if(scArrowAhead()){
    scEatArrow(); scSkipWs();
    TypeAST *r=parsePiOrType();
    TypeAST *n=mkTAST(TA_ARROW); n->a=l; n->b=r; return n;
  }
  return l;
}
static TypeAST *parseType(void){ return parsePiOrType(); }

/* ------------------------------------------------------------------ terms */
static Expr *parseFactor(void){
  scSkipWs();
  int line=g_scLine,col=g_scCol;
  unsigned char c=scCur();
  if(scIsIdentStart(c)){
    ScSave typeSv=scSave(); char *id=scReadIdentRun(); scSkipWs();
    if(strcmp(id,"type")==0&&scCur()=='('){
      scAdv(); g_depth++; scSkipWs();
      TypeAST *ta=parseType(); scSkipWs(); g_depth--;
      scExpectChar(')',"')' after type(...)");
      Expr *te=mkExpr(SA_TYPE,line,col); te->typeAst=ta; return te;
    }
    scRestore(typeSv);
  }
  if(c=='('){
    scAdv();
    int savedStops=g_nStops; g_nStops=0;
    g_depth++; scSkipWs();
    Expr *e=parseChain(); scSkipWs(); g_depth--;
    g_nStops=savedStops;
    scExpectChar(')',"')'");
    return e;
  }
  if(c=='<'){
    /* <i> t is path abstraction.  The ordinary pair form <f, g> remains
       unchanged; the lookahead only commits when a single identifier is
       followed by '>'. */
    ScSave pathSv=scSave();
    scAdv(); scSkipWs();
    if(scIsIdentStart(scCur())){
      char *bid=scReadIdentRun(); scSkipWs();
      if(scCur()=='>'){
        scAdv(); scSkipWs();
        Expr *lam=mkExpr(SA_PATHLAM,line,col); lam->name=bid; lam->a=parseChain(); return lam;
      }
    }
    scRestore(pathSv);
    scAdv();
    int savedStops=g_nStops; g_nStops=0;
    g_depth++; scSkipWs();
    Expr *a=parseChain(); scSkipWs();
    scExpectChar(',',"',' in <...>"); scSkipWs();
    Expr *b=parseChain(); scSkipWs(); g_depth--;
    g_nStops=savedStops;
    scExpectChar('>',"'>' in <...>");
    return mkBinE(SA_PAIR,a,b,line,col);
  }
  if(c=='['){
    /* case form [f, g]; without a comma this may be a mixfix pattern
       such as [_]: soft-fail back to the pattern matcher below. */
    ScSave sv=scSave();
    int savedStops=g_nStops;
    scAdv(); g_nStops=0; g_depth++; scSkipWs();
    Expr *a=parseChain(); scSkipWs();
    if(scCur()==','){
      scAdv(); scSkipWs();
      Expr *b=parseChain(); scSkipWs(); g_depth--;
      g_nStops=savedStops;
      scExpectChar(']',"']' in [...]");
      return mkBinE(SA_CASE,a,b,line,col);
    }
    g_nStops=savedStops;
    scRestore(sv);
  }
  /* literal TAG|raw|; asm|...| is an asm block */
  if(scIsIdentStart(c)){
    ScSave sv=scSave();
    char *id=scReadIdentRun();
    if(scCur()=='|'){
      scAdv();
      size_t st=g_scPos;
      while(scCur()&&scCur()!='|') scAdv();
      if(!scCur()) DIE(line,col,"unterminated literal %s|...",id);
      char *raw=xstrndup2(g_scSrc+st,g_scPos-st);
      scAdv(); /* closing | */
      if(strcmp(id,"asm")==0){ Expr *e=mkExpr(SA_ASM,line,col); e->asmText=raw; return e; }
      Expr *e=mkExpr(SA_LIT,line,col); e->tag=id; e->raw=raw; e->rawlen=strlen(raw); return e;
    }
    scRestore(sv);
  }
  /* mixfix prefix/wrapped forms: [_], #myfn_, if_ ... */
  for(int i=0;i<g_nMixPats;i++){
    MixPat *mp=&g_mixPats[i];
    if(!mp->chunks[0][0]) continue;
    Expr *m=scTryMixfixPrefix(mp);
    if(m) return m;
  }
  /* plain names: identifier run or symbol run */
  if(scIsIdentStart(scCur())){
    char *id=scReadIdentRun();
    return mkNameE(id,line,col);
  }
  if(scCur()=='~'&&!scIsSymChar(scAt(1))){
    int l=g_scLine,co=g_scCol; scAdv(); scSkipWsAll();
    Expr *r=mkExpr(SA_INEG,l,co); r->a=parseFactor(); return r;
  }
  if(scIsSymChar(scCur())){
    size_t st=g_scPos;
    for(;;){
      unsigned char ch=scCur();
      if(!scIsSymChar(ch)) break;
      if(ch=='-'&&scAt(1)=='-'&&scAt(2)!='>') break; /* a comment starts */
      scAdv();
    }
    char *id=xstrndup2(g_scSrc+st,g_scPos-st);
    return mkNameE(id,line,col);
  }
  DIE(line,col,"expected expression, found %s",scDescribe());
  return NULL;
}
static int scIAndAhead(void){
  if(scCur()==0xE2&&scAt(1)==0x88&&scAt(2)==0xA7) return 3;
  if(scCur()=='/'&&scAt(1)=='\\') return 2;
  return 0;
}
static int scIOrAhead(void){
  if(scCur()==0xE2&&scAt(1)==0x88&&scAt(2)==0xA8) return 3;
  if(scCur()=='\\'&&scAt(1)=='/') return 2;
  return 0;
}
static Expr *parseChain(void){
  Expr *left=parseFactor();
  for(;;){
    ScSave sv=scSave();
    scSkipWs();
    unsigned char c=scCur();
    if(!c) break;
    if(g_depth==0&&c=='\n') break;                 /* newline ends the chain */
    if(c==')'||c==','||c=='>'||c==']'||c==';') break;
    if(scAtStop()) break;                           /* next chunk belongs to an outer mixfix hole */
    if(scIAndAhead()){
      int line=g_scLine,col=g_scCol; int n=scIAndAhead();
      for(int i=0;i<n;i++) scAdv();
      scSkipWsAll();
      Expr *r=parseFactor();
      left=mkBinE(SA_IAND,left,r,line,col); continue;
    }
    if(scIOrAhead()){
      int line=g_scLine,col=g_scCol; int n=scIOrAhead();
      for(int i=0;i<n;i++) scAdv();
      scSkipWsAll();
      Expr *r=parseFactor();
      left=mkBinE(SA_IOR,left,r,line,col); continue;
    }
    if(scCompAhead()){
      int line=g_scLine,col=g_scCol;
      int isPathApp=(scCur()=='@');
      scEatComp(); scSkipWsAll();
      Expr *r=parseChain();
      Expr *comp=mkBinE(SA_COMP,left,r,line,col); comp->pathApp=isPathApp;
      return comp;
    }
    {
      Expr *m=NULL; int rest=0;
      if(scTryMixfixInfix(left,&m,&rest)){
        if(rest) return m;                          /* last hole consumed the rest */
        left=m; continue;
      }
      scRestore(sv); scSkipWs();
    }
    if(!scFactorStart()) break;
    {
      Expr *r=parseChain();                          /* juxtaposition = composition */
      return mkBinE(SA_COMP,left,r,left->line,left->col);
    }
  }
  return left;
}
static Expr *parseExpr(void){ return parseChain(); }

/* -------------------------------------------------------------- definitions */
static void defTerminator(void){
  /* inline whitespace only: a newline ends the definition */
  for(;;){
    unsigned char c=scCur();
    if(c==' '||c=='\t'||c=='\r'){ scAdv(); continue; }
    if(scCommentStart()){ scSkipComment(); continue; }
    break;
  }
  if(scCur()==';'){ scAdv(); return; }
  if(scCur()=='\n'){ scAdv(); return; }
  if(!scCur()) return;
  if(scLayerKwAhead()) return;
  DIE(g_scLine,g_scCol,"expected ';' or newline after definition, found %s",scDescribe());
}
/* A declaration name is a mixfix pattern: a maximal run of non-space,
   non-':' characters (holes are the '_' runs inside it). */
static char *scReadDeclPattern(void){
  size_t st=g_scPos;
  for(;;){
    unsigned char c=scCur();
    if(!c||c==' '||c=='\t'||c=='\r'||c=='\n'||c==':') break;
    scAdv();
  }
  if(g_scPos==st) DIE(g_scLine,g_scCol,"expected definition name, found %s",scDescribe());
  return xstrndup2(g_scSrc+st,g_scPos-st);
}
static void parseDefsInto(RawDef **defs,int *n,int *cap,int isElab){
  (void)isElab;
  for(;;){
    scSkipWsAll();
    while(scCur()==';'){ scAdv(); scSkipWsAll(); }
    if(!scCur()||scLayerKwAhead()) break;
    int line=g_scLine,col=g_scCol;
    if(scIdentAhead("type")){
      (void)scReadIdentRun(); scSkipWsAll();
      char *nm=scReadIdentEx("type name after 'type'");
      scSkipWsAll(); scExpectChar('=',"'=' in type definition"); scSkipWsAll();
      TypeAST *ty=parseType();
      TypeAlias al; al.name=nm; al.type=ty; al.line=line; al.col=col;
      PUSH(g_aliases,g_nAliases,g_capAliases,al);
      defTerminator();
      continue;
    }
    char *nm=scReadDeclPattern();
    scRegisterPattern(nm);
    scSkipWsAll(); scExpectChar(':',"':' after definition name"); scSkipWsAll();
    TypeAST *ty=parseType();
    Expr *body=NULL;
    {
      ScSave sv=scSave(); scSkipWsAll();
      if(scCur()=='='){ scAdv(); scSkipWsAll(); body=parseExpr(); }
      else scRestore(sv);
    }
    RawDef d; d.name=nm; d.type=ty; d.body=body; d.line=line; d.col=col; d.file=g_filename;
    PUSH((*defs),(*n),(*cap),d);
    defTerminator();
  }
}
static void scExpectKw(const char *kw){
  if(!scIdentAhead(kw)) DIE(g_scLine,g_scCol,"expected '%s', found %s",kw,scDescribe());
  (void)scReadIdentRun();
}
static char *scReadAsmBlock(const char *what){
  int line=g_scLine,col=g_scCol;
  ScSave sv=scSave();
  int ok=0;
  if(scIsIdentStart(scCur())){
    char *id=scReadIdentRun();
    ok=(strcmp(id,"asm")==0&&scCur()=='|');
  }
  if(!ok){ scRestore(sv); DIE(line,col,"expected asm|...| body for %s, found %s",what,scDescribe()); }
  scAdv();
  size_t st=g_scPos;
  while(scCur()&&scCur()!='|') scAdv();
  if(!scCur()) DIE(line,col,"unterminated asm|...| block");
  char *raw=xstrndup2(g_scSrc+st,g_scPos-st);
  scAdv();
  return raw;
}
static void parseProgram(void){
  for(;;){
    scSkipWsAll();
    while(scCur()==';'){ scAdv(); scSkipWsAll(); }
    if(!scCur()) break;
    int line=g_scLine,col=g_scCol;
    if(scIdentAhead("theory")){
      (void)scReadIdentRun(); scSkipWsAll();
      char *nm=scReadIdentEx("theory name"); scSkipWsAll();
      scExpectKw("is"); scSkipWsAll();
      TheoryLayer L; memset(&L,0,sizeof L); L.name=nm; L.line=line; L.file=g_filename;
      PUSH(g_theories,g_nTheories,g_capTheories,L);
      TheoryLayer *TL=&g_theories[g_nTheories-1];
      for(;;){
        scSkipWsAll();
        while(scCur()==';'){ scAdv(); scSkipWsAll(); }
        int imode=-1;
        if(scIdentAhead("protecting")) imode=IMP_PROTECTING;
        else if(scIdentAhead("extending")) imode=IMP_EXTENDING;
        else if(scIdentAhead("including")) imode=IMP_INCLUDING;
        if(imode<0) break;
        int il=g_scLine, ic=g_scCol;
        (void)scReadIdentRun(); scSkipWsAll();
        for(;;){
          char *inm=scReadIdentEx("theory name in import");
          TheoryImport imp; imp.mode=imode; imp.name=inm; imp.line=il; imp.col=ic; imp.file=g_filename;
          PUSH(TL->imports,TL->nImports,TL->capImports,imp);
          scSkipWs();
          if(scCur()==','){ scAdv(); scSkipWs(); continue; }
          break;
        }
        defTerminator();
      }
      parseDefsInto(&TL->defs,&TL->n,&TL->cap,0);
    } else if(scIdentAhead("impl")){
      (void)scReadIdentRun(); scSkipWsAll();
      char *nm=scReadIdentEx("theory name after 'impl'"); scSkipWsAll();
      scExpectKw("for"); scSkipWsAll();
      char *arch=scReadIdentEx("architecture after 'for'"); scSkipWsAll();
      scExpectKw("is"); scSkipWsAll();
      ImplLayer L; memset(&L,0,sizeof L); L.name=nm; L.arch=arch; L.line=line;
      PUSH(g_impls,g_nImpls,g_capImpls,L);
      parseDefsInto(&g_impls[g_nImpls-1].defs,&g_impls[g_nImpls-1].n,&g_impls[g_nImpls-1].cap,0);
    } else if(scIdentAhead("elaborate")){
      (void)scReadIdentRun(); scSkipWsAll();
      char *tag=scReadIdentEx("literal tag after 'elaborate'"); scSkipWsAll();
      scExpectKw("of"); scSkipWsAll();
      TypeAST *ty=parseType(); scSkipWsAll();
      scExpectKw("is"); scSkipWsAll();
      ElabLayer L; memset(&L,0,sizeof L); L.tag=tag; L.type=ty; L.line=line; L.embedded=g_parseEmbedded;
      PUSH(g_elabs,g_nElabs,g_capElabs,L);
      parseDefsInto(&g_elabs[g_nElabs-1].defs,&g_elabs[g_nElabs-1].n,&g_elabs[g_nElabs-1].cap,1);
    } else if(scIdentAhead("header")||scIdentAhead("footer")){
      int isHeader=scIdentAhead("header");
      (void)scReadIdentRun(); scSkipWsAll();
      scExpectKw("for"); scSkipWsAll();
      char *arch=scReadIdentEx("architecture"); scSkipWsAll();
      scExpectKw("is"); scSkipWsAll();
      char *txt=scReadAsmBlock(isHeader?"header":"footer");
      AsmBlockLayer L; L.arch=arch; L.text=txt; L.line=line;
      if(isHeader) PUSH(g_headers,g_nHeaders,g_capHeaders,L);
      else PUSH(g_footers,g_nFooters,g_capFooters,L);
      if(scCur()==';') scAdv();
    } else if(scIdentAhead("main")){
      (void)scReadIdentRun(); scSkipWsAll();
      scExpectKw("is"); scSkipWsAll();
      if(g_nMains>0) DIE(line,col,"duplicate 'main' layer");
      g_nMains++; g_mainLine=line; g_mainCol=col; g_mainFile=g_filename; g_mainExpr=parseExpr();
      if(scCur()==';') scAdv();
    } else {
      DIE(line,col,"expected layer ('theory', 'impl', 'elaborate', 'header', 'footer' or 'main'), found %s",scDescribe());
    }
  }
}

/* ------------------------------------------- type AST -> Ty conversion */
static TypeAlias *findAlias(const char *name){ for(int i=0;i<g_nAliases;i++) if(strcmp(g_aliases[i].name,name)==0) return &g_aliases[i]; return NULL; }
static TypeAST *cloneTAST(TypeAST *t);
static NatAST *cloneNatAST(NatAST *n){ if(!n) return NULL; NatAST *r=mkNatAST(n->kind); *r=*n; r->a=cloneNatAST(n->a); r->b=cloneNatAST(n->b); if(n->name) r->name=xstrdup(n->name); return r; }
static TypeAST *cloneTAST(TypeAST *t){
  if(!t) return NULL;
  TypeAST *r=mkTAST(t->kind); *r=*t;
  r->a=cloneTAST(t->a); r->b=cloneTAST(t->b); r->binderTy=cloneTAST(t->binderTy); r->nat=cloneNatAST(t->nat);
  r->index=cloneExpr(t->index); r->indexB=cloneExpr(t->indexB);
  r->typeIndex=cloneTAST(t->typeIndex); r->typeIndexB=cloneTAST(t->typeIndexB);
  if(t->name) r->name=xstrdup(t->name);
  if(t->tag) r->tag=xstrdup(t->tag);
  if(t->binderName) r->binderName=xstrdup(t->binderName);
  return r;
}
static int nameInList(char **list,int n,const char *s){ for(int i=0;i<n;i++) if(strcmp(list[i],s)==0) return 1; return 0; }
static TypeAST *expandAliases(TypeAST *t,char **bound,int nBound,char **stack,int nStack,int line,int col){
  if(!t) return NULL;
  if(t->kind==TA_VAR&&!nameInList(bound,nBound,t->name)){
    TypeAlias *al=findAlias(t->name);
    if(al){
      if(nameInList(stack,nStack,t->name)) die_at(g_filename,line,col,"cyclic type alias involving '%s'",t->name);
      char *ns[64]; int nn=0; for(int i=0;i<nStack&&nn<64;i++) ns[nn++]=stack[i]; if(nn<64) ns[nn++]=al->name;
      return expandAliases(cloneTAST(al->type),bound,nBound,ns,nn,line,col);
    }
    return t;
  }
  TypeAST *r=cloneTAST(t);
  if(t->kind==TA_PI){
    char *nb[128]; int nn=0; for(int i=0;i<nBound&&nn<128;i++) nb[nn++]=bound[i];
    if(t->binderName&&nn<128) nb[nn++]=t->binderName;
    if(t->binderTy) r->binderTy=expandAliases(t->binderTy,bound,nBound,stack,nStack,line,col);
    r->b=expandAliases(t->b,nb,nn,stack,nStack,line,col);
    return r;
  }
  if(t->a) r->a=expandAliases(t->a,bound,nBound,stack,nStack,line,col);
  if(t->b) r->b=expandAliases(t->b,bound,nBound,stack,nStack,line,col);
  if(t->typeIndex) r->typeIndex=expandAliases(t->typeIndex,bound,nBound,stack,nStack,line,col);
  if(t->typeIndexB) r->typeIndexB=expandAliases(t->typeIndexB,bound,nBound,stack,nStack,line,col);
  if(t->binderTy) r->binderTy=expandAliases(t->binderTy,bound,nBound,stack,nStack,line,col);
  return r;
}
static TypeAST *expandAliasesTop(TypeAST *t,int line,int col){ return expandAliases(t,NULL,0,NULL,0,line,col); }

typedef struct { char *name; int kind; /*1 nat 2 tag 3 ty*/ NatVar *nat; TagVar *tag; TyVar *tvar; Ty *binderTy; } ConvBind;
static ConvBind g_convScope[128]; static int g_nConvScope=0;
static long long g_elabLen=-1;
static ConvBind *convLookup(const char *name){ for(int i=g_nConvScope-1;i>=0;i--) if(strcmp(g_convScope[i].name,name)==0) return &g_convScope[i]; return NULL; }
typedef struct { char *name; TyVar *tv; NatVar *nv; TagVar *gv; } FreeVarEnt;
static FreeVarEnt g_freeVars[512]; static int g_nFreeVars=0;
static FreeVarEnt *freeVarEnt(const char *name){
  for(int i=0;i<g_nFreeVars;i++) if(strcmp(g_freeVars[i].name,name)==0) return &g_freeVars[i];
  if(g_nFreeVars>=512) die_at(g_filename,1,1,"too many type variables");
  FreeVarEnt *e=&g_freeVars[g_nFreeVars++]; memset(e,0,sizeof *e); e->name=xstrdup(name); return e;
}
static void freeVarsReset(void){ g_nFreeVars=0; }
static NatExpr *convertNat(NatAST *n,int line,int col){
  if(!n) return mkNatLit(0);
  if(n->kind==NKAST_LIT) return mkNatLit(n->lit);
  if(n->kind==NKAST_VAR){
    if(strcmp(n->name,"%len")==0){
      if(g_elabLen>=0) return mkNatLit(g_elabLen);
      die_at(g_filename,line,col,"%%len is only available in an 'elaborate ... of <type>' header");
    }
    ConvBind *b=convLookup(n->name);
    if(b){ if(b->kind!=1) die_at(g_filename,line,col,"binder '%s' is not a nat index",n->name); return mkNatVarE(b->nat); }
    { FreeVarEnt *fe=freeVarEnt(n->name); if(!fe->nv) fe->nv=newNatVar(n->name,0); return mkNatVarE(fe->nv); }
  }
  return mkNatBin(n->kind==NKAST_ADD?NK_ADD:NK_MUL,convertNat(n->a,line,col),convertNat(n->b,line,col));
}
static Core *indexFromExpr(Expr *e,int line,int col);
static Core *makeTypeValue(Ty *t,int line,int col);
static Ty *convertTypeBind(TypeAST *t,int line,int col);
static Ty *convertTypeBind(TypeAST *t,int line,int col){
  (void)line;(void)col;
  switch(t->kind){
   case TA_VAR: {
     ConvBind *b=convLookup(t->name);
     if(b){ if(b->kind!=3) die_at(g_filename,line,col,"binder '%s' cannot be used as a type",t->name); return mkVarTy(b->tvar); }
     { FreeVarEnt *fe=freeVarEnt(t->name); if(!fe->tv) fe->tv=newTyVar(t->name,0); return mkVarTy(fe->tv); } }
   case TA_UNIT: return tyUnit();
   case TA_EMPTY: return tyEmpty();
   case TA_INTERVAL: return tyInterval();
   case TA_UNIVERSE: return tyUniverse();
   case TA_HOLE: return mkVarTy(newTyVar("%t",0));
   case TA_PROD: { Ty *r=mkBin(TY_PROD,convertTypeBind(t->a,line,col),convertTypeBind(t->b,line,col)); return r; }
   case TA_SUM: { Ty *r=mkBin(TY_SUM,convertTypeBind(t->a,line,col),convertTypeBind(t->b,line,col)); return r; }
   case TA_ARROW: { Ty *r=mkBin(TY_ARROW,convertTypeBind(t->a,line,col),convertTypeBind(t->b,line,col)); return r; }
   case TA_PATH: {
     Ty *r=mkBin(TY_PATH,convertTypeBind(t->a,line,col),NULL);
     r->line=line; r->col=col;
     if(t->index) r->term=indexFromExpr(t->index,line,col);
     if(t->indexB) r->termB=indexFromExpr(t->indexB,line,col);
     if(t->typeIndex) r->typeA=convertTypeBind(t->typeIndex,line,col);
     if(t->typeIndexB) r->typeB=convertTypeBind(t->typeIndexB,line,col);
     return r; }
   case TA_BITS: return mkBitsNat(convertNat(t->nat,line,col));
   case TA_INLET: case TA_OUTLET: {
     ConvBind *b=convLookup(t->tag);
     TagExpr *tg;
     if(b){ if(b->kind!=2) die_at(g_filename,line,col,"binder '%s' is not a tag index",t->tag); tg=mkTagVarE(b->tag); }
     else if(strlen(t->tag)==1&&islower((unsigned char)t->tag[0])){ FreeVarEnt *fe=freeVarEnt(t->tag); if(!fe->gv) fe->gv=newTagVar(t->tag,0); tg=mkTagVarE(fe->gv); }
     else tg=mkTagLit(t->tag);
     /* Note: a bare identifier tag that is a Pi tag-binder resolves above;
        otherwise it is a literal tag (inlet[stdout]). */
     return mkTagged(t->kind==TA_INLET?TY_INLET:TY_OUTLET,tg); }
   case TA_PI: {
     Ty *pi=mkTy(TY_PI); pi->binderTy=NULL;
     ConvBind bind; memset(&bind,0,sizeof bind); bind.name=t->binderName;
     if(t->binderSort==1){ bind.kind=1; bind.nat=newNatVar(t->binderName,1); pi->piNat=bind.nat; pi->binderTy=tyNatSort(); }
     else if(t->binderSort==2){ bind.kind=2; bind.tag=newTagVar(t->binderName,1); pi->piTag=bind.tag; pi->binderTy=tyTagSort(); }
     else if(t->binderSort==3){ bind.kind=3; bind.binderTy=tyInterval(); bind.tvar=newTyVar(t->binderName,1); pi->binderTy=tyInterval(); }
     else {
       bind.kind=3; bind.binderTy=convertTypeBind(t->binderTy,line,col); pi->binderTy=bind.binderTy;
       Ty *bt=resolveTy(bind.binderTy);
       if(bt&&bt->kind==TY_VAR) bind.tvar=bt->var; else bind.tvar=newTyVar(t->binderName,1);
     }
     if(g_nConvScope>=128) die_at(g_filename,line,col,"too many pi binders");
     g_convScope[g_nConvScope++]=bind;
     pi->body=convertTypeBind(t->b,line,col);
     g_nConvScope--;
     pi->body=pi->body; /* binder ty/nat stored on pi node */
     (void)pi;
     return pi; }
   case TA_SORT: return tyNatSort();
   case TA_EL: {
     Ty *r=t->index?tyElTerm(indexFromExpr(t->index,line,col)):tyEl(t->name);
     r->line=line; r->col=col; return r; }
   default: die_at(g_filename,line,col,"internal: bad type AST"); return NULL;
  }
}
static Ty *convertTypeAt(TypeAST *t,int line,int col){ freeVarsReset(); return convertTypeBind(t,line,col); }

/* ------------------------------------------------------------- symbols */
typedef struct Core Core;
typedef struct {
  char *name;          /* full name (elab internal: "hex.step") */
  char *theory;        /* declaring theory, or "" */
  Ty *scheme; SchemeVars schemeVars;
  Expr *surfBody; Core *coreBody;
  int primId;          /* -1 if user def */
  int line,col; int hasDecl; const char *file;
  int reachable;
} Symbol;
static Symbol *g_syms=NULL; static int g_nSyms=0,g_capSyms=0;
static Symbol *symNew(const char *name){
  Symbol s; memset(&s,0,sizeof s); s.name=xstrdup(name); s.theory=xstrdup(""); s.primId=-1; s.line=1; s.col=1; s.file=g_filename;
  PUSH(g_syms,g_nSyms,g_capSyms,s); return &g_syms[g_nSyms-1];
}
static Symbol *symFind(const char *name){ for(int i=0;i<g_nSyms;i++) if(strcmp(g_syms[i].name,name)==0) return &g_syms[i]; return NULL; }
static int symIndex(Symbol *s){ return (int)(s-g_syms); }

/* alpha-equality of two schemes (different var objects, same structure) */
static int schemeVarsEq(Ty *a,Ty *b,PtrMap *tm,PtrMap *nm,PtrMap *gm);
static int schemeVarsEq(Ty *a,Ty *b,PtrMap *tm,PtrMap *nm,PtrMap *gm){
  a=resolveTy(a); b=resolveTy(b); if(!a||!b) return 0;
  if(a->kind!=b->kind) return 0;
  switch(a->kind){
   case TY_VAR: { void *d=mapGet(tm,a->var); if(d) return d==b->var; mapPut(tm,a->var,b->var); return 1; }
   case TY_PROD: case TY_SUM: case TY_ARROW: return schemeVarsEq(a->a,b->a,tm,nm,gm)&&schemeVarsEq(a->b,b->b,tm,nm,gm);
   case TY_PATH: {
     if(!schemeVarsEq(a->a,b->a,tm,nm,gm)) return 0;
     int au=isUniversePath(a), bu=isUniversePath(b);
     if(au!=bu) return 0;
     if(au){
       int ac=(a->typeA!=NULL)||(a->typeB!=NULL), bc=(b->typeA!=NULL)||(b->typeB!=NULL);
       if(ac&&bc){
         if(!a->typeA||!a->typeB||!b->typeA||!b->typeB) return 0;
         return schemeVarsEq(a->typeA,b->typeA,tm,nm,gm)&&schemeVarsEq(a->typeB,b->typeB,tm,nm,gm);
       }
       return !(ac!=bc);
     }
     int ac=(a->term!=NULL)||(a->termB!=NULL), bc=(b->term!=NULL)||(b->termB!=NULL);
     if(ac&&bc){
       if(!a->term||!a->termB||!b->term||!b->termB) return 0;
       return coreTermsEqual(a->term,b->term)&&coreTermsEqual(a->termB,b->termB);
     }
     return !(ac!=bc);
   }
   case TY_TERM: return coreTermsEqual(a->term,b->term);
   case TY_EL:
     if(a->term||b->term) return coreTermsEqual(a->term,b->term);
     return a->elName&&b->elName&&strcmp(a->elName,b->elName)==0;
   case TY_BITS: {
     Aff x=affineOf(a->nat), y=affineOf(b->nat);
     if(x.konst!=y.konst||x.n!=y.n) return 0;
     for(int i=0;i<x.n;i++){
       void *d=mapGet(nm,x.t[i].var); int found=0;
       for(int j=0;j<y.n;j++){
         if(d&&(NatVar*)d==y.t[j].var&&x.t[i].coeff==y.t[j].coeff) found=1;
         if(!d&&y.t[j].coeff==x.t[i].coeff&&!mapGet(nm,x.t[i].var)){ /* candidate */ }
       }
       if(d){ if(!found) return 0; }
       else {
         /* find an unmapped y term with same coeff */
         int done=0;
         for(int j=0;j<y.n&&!done;j++){ int used=0; for(int k=0;k<nm->n;k++) if(nm->dst[k]==y.t[j].var) used=1; if(!used&&y.t[j].coeff==x.t[i].coeff){ mapPut(nm,x.t[i].var,y.t[j].var); done=1; } }
         if(!done) return 0;
       }
     }
     return 1; }
   case TY_INLET: case TY_OUTLET: {
     TagExpr *x=resolveTag(a->tag), *y=resolveTag(b->tag);
     if(x->kind==TK_LITTAG||y->kind==TK_LITTAG) return x->kind==y->kind&&strcmp(x->lit,y->lit)==0;
     void *d=mapGet(gm,x->var); if(d) return d==y->var; mapPut(gm,x->var,y->var); return 1; }
   case TY_PI: {
     if(!schemeVarsEq(a->binderTy,b->binderTy,tm,nm,gm)) return 0;
     if(a->piNat||b->piNat){ if(!(a->piNat&&b->piNat)) return 0; mapPut(nm,a->piNat,b->piNat); }
     if(a->piTag||b->piTag){ if(!(a->piTag&&b->piTag)) return 0; mapPut(gm,a->piTag,b->piTag); }
     return schemeVarsEq(a->body,b->body,tm,nm,gm); }
   default: return 1;
  }
}
static int schemesAlphaEqual(Ty *a,Ty *b){ PtrMap tm,nm,gm; memset(&tm,0,sizeof tm); memset(&nm,0,sizeof nm); memset(&gm,0,sizeof gm); return schemeVarsEq(a,b,&tm,&nm,&gm); }

/* --------------------------------------------------------------- core AST */
enum { C_VAR, C_CONST, C_ASM, C_BITSCONST, C_LAM, C_APP, C_COMP, C_PAIR, C_CASE, C_UNIT,
       C_I0, C_I1, C_INEG, C_IAND, C_IOR, C_PATHLAM, C_PATHAPP, C_REFL, C_TYPE };
typedef struct BinderInfo {
  char *name; Ty *type; NatVar *nat; TagVar *tag;
  int isNat,isTag; /* binder used at nat/tag sort */
} BinderInfo;
static BinderInfo *g_binders=NULL; static int g_nBinders=0,g_capBinders=0;
static int newBinder(const char *name){
  BinderInfo b; memset(&b,0,sizeof b); b.name=xstrdup(name);
  b.type=mkVarTy(newTyVar(name,0)); b.nat=newNatVar(name,0); b.tag=newTagVar(name,0);
  PUSH(g_binders,g_nBinders,g_capBinders,b); return g_nBinders-1;
}
struct Core {
  int kind; int line,col;
  Ty *type;
  int binderId;            /* C_VAR */
  int symIdx;              /* C_CONST (-1 until a deferred index is resolved) */
  char *symName;           /* C_CONST name, also used for forward type indices */
  char *asmText;           /* C_ASM */
  long long bitsN; unsigned long long bitsW; /* C_BITSCONST */
  Core *a,*b,*c;           /* app f/a; pair a/b; case f/g/s */
  /* C_LAM */
  int nb; int *binderIds; Pattern *pat;
  int **patSteps; int *patStepsLen; /* per binder, 0=left 1=right */
  Core *body;
  int *captures; int ncap; int capturesDone;
  int queued; char codeLabel[80]; char asmCodeLabel[80]; char asmDataLabel[80]; int asmEmitted;
  Ty *litType;
  Ty *typeValue;           /* C_TYPE: a type value living in U */
};
static Core *mkCore(int kind,int line,int col){ Core *e=xmalloc(sizeof *e); memset(e,0,sizeof *e); e->kind=kind; e->line=line; e->col=col; e->symIdx=-1; return e; }

/* ------------------------------------------------ dependent term indices
 * Type indices are core terms, rather than strings.  A small, separate
 * construction path is used here: surface composition in an index is a
 * C_COMP node, while C_APP is genuine application.  This distinction is
 * important for normalization (composition is associative; application is
 * not).  Regular program desugaring continues to use its existing C_APP
 * representation. */
static Core *indexConst(const char *name,int line,int col){
  Core *e=mkCore(C_CONST,line,col); e->symName=xstrdup(name); return e;
}
static Core *indexFromExpr(Expr *e,int line,int col){
  if(!e) return NULL;
  Core *r=NULL;
  switch(e->kind){
   case SA_NAME:
     if(strcmp(e->name,"i0")==0) r=mkCore(C_I0,e->line,e->col);
     else if(strcmp(e->name,"i1")==0) r=mkCore(C_I1,e->line,e->col);
     else {
       r=indexConst(e->name,e->line,e->col);
       Symbol *s=symFind(e->name); if(s) r->symIdx=symIndex(s);
     }
     break;
   case SA_ASM: r=mkCore(C_ASM,e->line,e->col); r->asmText=xstrdup(e->asmText?e->asmText:""); break;
   case SA_BITSCONST: r=mkCore(C_BITSCONST,e->line,e->col); r->bitsN=e->bitsN; r->bitsW=e->bitsW; break;
   case SA_TYPE: r=makeTypeValue(convertTypeAt(expandAliasesTop(e->typeAst,line,col),line,col),e->line,e->col); break;
   case SA_INEG: {
     Core *r=mkCore(C_INEG,e->line,e->col); r->a=indexFromExpr(e->a,line,col); return r; }
   case SA_IAND: {
     Core *r=mkCore(C_IAND,e->line,e->col); r->a=indexFromExpr(e->a,line,col); r->b=indexFromExpr(e->b,line,col); return r; }
   case SA_IOR: {
     Core *r=mkCore(C_IOR,e->line,e->col); r->a=indexFromExpr(e->a,line,col); r->b=indexFromExpr(e->b,line,col); return r; }
   case SA_COMP:
     r=mkCore(e->pathApp?C_PATHAPP:C_COMP,e->line,e->col);
     r->a=indexFromExpr(e->a,line,col); r->b=indexFromExpr(e->b,line,col); break;
   case SA_PAIR: r=mkCore(C_PAIR,e->line,e->col); r->a=indexFromExpr(e->a,line,col); r->b=indexFromExpr(e->b,line,col); break;
   case SA_CASE: r=mkCore(C_CASE,e->line,e->col); r->a=indexFromExpr(e->a,line,col); r->b=indexFromExpr(e->b,line,col); break;
   case SA_MIXFIX: {
     Symbol *s=symFind(e->name); r=indexConst(e->name,e->line,e->col); if(s) r->symIdx=symIndex(s);
     for(int i=0;i<e->nargs;i++){ Core *app=mkCore(C_APP,e->line,e->col); app->a=r; app->b=indexFromExpr(e->args[i],line,col); r=app; }
     break; }
   default: DIE(e->line,e->col,"this surface form is not supported as a closed type index"); return NULL;
  }
  (void)line;(void)col; return r;
}

static Core *cloneCore(Core *e){
  if(!e) return NULL;
  Core *r=mkCore(e->kind,e->line,e->col); *r=*e;
  r->a=cloneCore(e->a); r->b=cloneCore(e->b); r->c=cloneCore(e->c); r->body=cloneCore(e->body);
  if(e->symName) r->symName=xstrdup(e->symName);
  if(e->asmText) r->asmText=xstrdup(e->asmText);
  return r;
}
static Core *coreSubst(Core *e,int bid,Core *replacement){
  if(!e) return NULL;
  if(e->kind==C_VAR&&e->binderId==bid) return cloneCore(replacement);
  if(e->kind==C_LAM){
    for(int i=0;i<e->nb;i++) if(e->binderIds[i]==bid) return cloneCore(e);
  }
  Core *r=mkCore(e->kind,e->line,e->col); *r=*e;
  r->a=coreSubst(e->a,bid,replacement); r->b=coreSubst(e->b,bid,replacement);
  r->c=coreSubst(e->c,bid,replacement); r->body=coreSubst(e->body,bid,replacement);
  return r;
}
static Core *coreBinary(int kind,Core *a,Core *b,Core *src){
  Core *r=mkCore(kind,src?src->line:1,src?src->col:1); r->a=a; r->b=b; return r;
}
static Core *indexSimpleLam(int bid,Core *body,Core *src){
  Core *l=mkCore(C_LAM,src?src->line:1,src?src->col:1);
  l->nb=1; l->binderIds=xmalloc(sizeof(int)); l->binderIds[0]=bid; l->body=body;
  l->pat=xmalloc(sizeof(Pattern)); memset(l->pat,0,sizeof(Pattern)); l->pat->name="%ctx";
  l->patSteps=xmalloc(sizeof(int*)); l->patSteps[0]=xmalloc(sizeof(int)); l->patSteps[0][0]=0;
  l->patStepsLen=xmalloc(sizeof(int)); l->patStepsLen[0]=0;
  return l;
}
static const char *coreConstName(Core *e){
  if(!e||e->kind!=C_CONST) return NULL;
  if(e->symName) return e->symName;
  if(e->symIdx>=0&&e->symIdx<g_nSyms) return g_syms[e->symIdx].name;
  return NULL;
}
static int coreConstIs(Core *e,const char *name){ const char *n=coreConstName(e); return n&&strcmp(n,name)==0; }
static int isCccTransport(Core *e){
  return e&&e->kind==C_CONST&&coreConstIs(e,"transport")&&e->symIdx>=0&&e->symIdx<g_nSyms&&
         strcmp(g_syms[e->symIdx].theory,"CCC")==0;
}
static int coreHasPathType(Core *e){
  if(!e) return 0;
  if(e->kind==C_REFL||e->kind==C_PATHLAM||e->kind==C_PATHAPP) return 1;
  if(e->type){ Ty *t=resolveTy(e->type); if(t&&t->kind==TY_PATH) return 1; }
  if(e->kind==C_CONST&&e->symIdx>=0&&e->symIdx<g_nSyms){
    Ty *t=resolveTy(g_syms[e->symIdx].scheme);
    return t&&t->kind==TY_PATH;
  }
  return 0;
}
static Core *makeTypeValue(Ty *t,int line,int col){
  Core *r=mkCore(C_TYPE,line,col);
  r->typeValue=t; r->type=tyUniverse(); return r;
}

/* Normalization is deliberately only for closed, point-free index terms.
   Constants and asm blocks stay opaque; in particular, a user definition
   is not unfolded merely because its body happens to be `id`. */
static Core *normCoreFuel(Core *e,int fuel){
  if(!e) return NULL;
  if(++fuel>10000) return e;
  switch(e->kind){
   case C_VAR: case C_ASM: case C_BITSCONST: case C_UNIT: case C_I0: case C_I1: case C_TYPE: return e;
   case C_CONST:
     if(e->symIdx>=0&&e->symIdx<g_nSyms&&g_syms[e->symIdx].coreBody){
       Ty *st=resolveTy(g_syms[e->symIdx].scheme);
       if(st&&st->kind==TY_UNIVERSE&&g_syms[e->symIdx].coreBody->kind==C_TYPE)
         return normCoreFuel(g_syms[e->symIdx].coreBody,fuel+1);
     }
     return e;
   case C_COMP: {
     Core *f=normCoreFuel(e->a,fuel), *g=normCoreFuel(e->b,fuel);
     if(coreConstIs(f,"id")) return g;
     if(coreConstIs(g,"id")) return f;
     if(coreConstIs(f,"unit")) return f; /* terminal object uniqueness */
     if(f->kind==C_LAM||coreConstIs(f,"fst")||coreConstIs(f,"snd")||coreConstIs(f,"apply")||coreConstIs(f,"curry")){
       return normCoreFuel(coreBinary(C_APP,f,g,e),fuel);
     }
     if(f->kind==C_COMP){
       Core *right=coreBinary(C_COMP,f->b,g,e);
       return normCoreFuel(coreBinary(C_COMP,f->a,right,e),fuel);
     }
     return coreBinary(C_COMP,f,g,e);
   }
   case C_APP: {
     Core *f=normCoreFuel(e->a,fuel), *x=normCoreFuel(e->b,fuel);
     if(f->kind==C_LAM&&f->nb==1&&f->pat&&!f->pat->isPair)
       return normCoreFuel(coreSubst(f->body,f->binderIds[0],x),fuel);
     if(f->kind==C_PATHLAM) return normCoreFuel(coreBinary(C_APP,f->body,x,e),fuel);
     if(coreConstIs(f,"id")) return x;
     if(coreConstIs(f,"unit")){ Core *u=mkCore(C_UNIT,e->line,e->col); return u; }
     if(coreConstIs(f,"fst")&&x->kind==C_PAIR) return normCoreFuel(x->a,fuel);
     if(coreConstIs(f,"snd")&&x->kind==C_PAIR) return normCoreFuel(x->b,fuel);
     if(coreConstIs(f,"apply")&&x->kind==C_PAIR){
       return normCoreFuel(coreBinary(C_APP,x->a,x->b,e),fuel);
     }
     if(coreConstIs(f,"curry")){
       int bx=newBinder("%curry1"), by=newBinder("%curry2");
       Core *vx=mkCore(C_VAR,e->line,e->col); vx->binderId=bx;
       Core *vy=mkCore(C_VAR,e->line,e->col); vy->binderId=by;
       Core *pair=coreBinary(C_PAIR,vx,vy,e);
       Core *inner=coreBinary(C_APP,cloneCore(f),pair,e);
       Core *lamY=indexSimpleLam(by,inner,e);
       Core *lamX=indexSimpleLam(bx,lamY,e);
       return normCoreFuel(lamX,fuel);
     }
     return coreBinary(C_APP,f,x,e);
   }
   case C_PATHAPP: {
     Core *f=normCoreFuel(e->a,fuel), *x=normCoreFuel(e->b,fuel);
     /* A named path definition is unfolded only when its body is a path
        constructor; opaque paths remain opaque. */
     if(f->kind==C_CONST&&f->symIdx>=0&&f->symIdx<g_nSyms&&g_syms[f->symIdx].coreBody){
       Core *body=g_syms[f->symIdx].coreBody;
       if(body->kind==C_REFL||body->kind==C_PATHLAM) f=normCoreFuel(body,fuel+1);
     }
     if(f->kind==C_REFL){
       if(f->a) return normCoreFuel(f->a,fuel);
       Ty *pt=f->type?resolveTy(f->type):NULL;
       if(pt&&pt->kind==TY_PATH&&pt->typeA&&pt->typeB){
         Ty *endpoint=(x&&x->kind==C_I1)?pt->typeB:pt->typeA;
         return makeTypeValue(endpoint,e->line,e->col);
       }
     }
     if(f->kind==C_PATHLAM) return normCoreFuel(coreBinary(C_APP,f->body,x,e),fuel);
     if(!coreHasPathType(f)) return normCoreFuel(coreBinary(C_APP,f,x,e),fuel);
     return coreBinary(C_PATHAPP,f,x,e);
   }
   case C_PAIR: return coreBinary(C_PAIR,normCoreFuel(e->a,fuel),normCoreFuel(e->b,fuel),e);
   case C_CASE: {
     Core *r=mkCore(C_CASE,e->line,e->col); *r=*e;
     r->a=normCoreFuel(e->a,fuel); r->b=normCoreFuel(e->b,fuel); r->c=normCoreFuel(e->c,fuel); return r;
   }
   case C_LAM: {
     Core *r=mkCore(C_LAM,e->line,e->col); *r=*e; r->body=normCoreFuel(e->body,fuel); return r;
   }
   case C_PATHLAM: {
     Core *r=mkCore(C_PATHLAM,e->line,e->col); *r=*e; r->body=normCoreFuel(e->body,fuel); return r;
   }
   case C_REFL: {
     Core *r=mkCore(C_REFL,e->line,e->col); *r=*e; r->a=normCoreFuel(e->a,fuel); return r;
   }
   case C_INEG: {
     Core *a=normCoreFuel(e->a,fuel);
     if(a->kind==C_I0) return mkCore(C_I1,e->line,e->col);
     if(a->kind==C_I1) return mkCore(C_I0,e->line,e->col);
     if(a->kind==C_INEG) return a->a;
     if(a->kind==C_IAND){
       Core *na=mkCore(C_INEG,e->line,e->col); na->a=a->a;
       Core *nb=mkCore(C_INEG,e->line,e->col); nb->a=a->b;
       return normCoreFuel(coreBinary(C_IOR,na,nb,e),fuel);
     }
     if(a->kind==C_IOR){
       Core *na=mkCore(C_INEG,e->line,e->col); na->a=a->a;
       Core *nb=mkCore(C_INEG,e->line,e->col); nb->a=a->b;
       return normCoreFuel(coreBinary(C_IAND,na,nb,e),fuel);
     }
     Core *r=mkCore(C_INEG,e->line,e->col); r->a=a; return r;
   }
   case C_IAND: {
     Core *a=normCoreFuel(e->a,fuel), *b=normCoreFuel(e->b,fuel);
     if(a->kind==C_I0||b->kind==C_I0) return mkCore(C_I0,e->line,e->col);
     if(a->kind==C_I1) return b;
     if(b->kind==C_I1) return a;
     if(coreTermsEqual(a,b)) return a;
     return coreBinary(C_IAND,a,b,e);
   }
   case C_IOR: {
     Core *a=normCoreFuel(e->a,fuel), *b=normCoreFuel(e->b,fuel);
     if(a->kind==C_I1||b->kind==C_I1) return mkCore(C_I1,e->line,e->col);
     if(a->kind==C_I0) return b;
     if(b->kind==C_I0) return a;
     if(coreTermsEqual(a,b)) return a;
     return coreBinary(C_IOR,a,b,e);
   }
   default: return e;
  }
}
static Core *normaliseCore(Core *e){ return normCoreFuel(e,0); }

static int patternShapeEq(Pattern *a,Pattern *b){
  if(!a||!b) return a==b;
  if(a->isPair!=b->isPair) return 0;
  if(!a->isPair) return 1;
  return patternShapeEq(a->l,b->l)&&patternShapeEq(a->r,b->r);
}
static int coreEqMapped(Core *a,Core *b,PtrMap *ab,PtrMap *ba){
  if(a==b) return 1;
  if(!a||!b||a->kind!=b->kind) return 0;
  switch(a->kind){
   case C_VAR: {
     void *keyA=(void*)(intptr_t)(a->binderId+1), *keyB=(void*)(intptr_t)(b->binderId+1);
     void *d=mapGet(ab,keyA), *d2=mapGet(ba,keyB);
     if(d||d2) return d==keyB&&d2==keyA;
     if(a->binderId!=b->binderId) return 0;
     mapPut(ab,keyA,keyB); mapPut(ba,keyB,keyA); return 1;
   }
   case C_CONST:
     if(a->symIdx>=0&&b->symIdx>=0) return a->symIdx==b->symIdx;
     { const char *an=coreConstName(a), *bn=coreConstName(b); return an&&bn&&strcmp(an,bn)==0; }
   case C_ASM: return strcmp(a->asmText?a->asmText:"",b->asmText?b->asmText:"")==0;
   case C_BITSCONST: return a->bitsN==b->bitsN&&a->bitsW==b->bitsW;
   case C_UNIT: case C_I0: case C_I1: return 1;
   case C_TYPE: return typesDefEq(a->typeValue,b->typeValue);
   case C_APP: case C_COMP: case C_PAIR: case C_PATHAPP: case C_IAND: case C_IOR:
     return coreEqMapped(a->a,b->a,ab,ba)&&coreEqMapped(a->b,b->b,ab,ba);
   case C_CASE:
     return coreEqMapped(a->a,b->a,ab,ba)&&coreEqMapped(a->b,b->b,ab,ba)&&coreEqMapped(a->c,b->c,ab,ba);
   case C_REFL: case C_INEG: return coreEqMapped(a->a,b->a,ab,ba);
   case C_LAM:
     if(a->nb!=b->nb||!patternShapeEq(a->pat,b->pat)) return 0;
     for(int i=0;i<a->nb;i++){
       void *ka=(void*)(intptr_t)(a->binderIds[i]+1), *kb=(void*)(intptr_t)(b->binderIds[i]+1);
       mapPut(ab,ka,kb); mapPut(ba,kb,ka);
     }
     return coreEqMapped(a->body,b->body,ab,ba);
   case C_PATHLAM: return coreEqMapped(a->body,b->body,ab,ba);
   default: return 0;
  }
}
static int coreTermsEqual(Core *a,Core *b){
  if(a==b) return 1;
  if(!a||!b) return 0;
  Core *na=normaliseCore(a), *nb=normaliseCore(b);
  PtrMap ab,ba; memset(&ab,0,sizeof ab); memset(&ba,0,sizeof ba);
  return coreEqMapped(na,nb,&ab,&ba);
}
static void prettyCore(StrBuf *b,Core *e){
  if(!e){ sb_adds(b,"?"); return; }
  switch(e->kind){
   case C_VAR: {
     const char *n="?"; if(e->binderId>=0&&e->binderId<g_nBinders) n=g_binders[e->binderId].name;
     sb_adds(b,n); return; }
   case C_CONST: sb_adds(b,coreConstName(e)?coreConstName(e):"?"); return;
   case C_ASM: sb_adds(b,"asm"); return;
   case C_BITSCONST: sb_addf(b,"bits[%lld]",e->bitsN); return;
   case C_UNIT: sb_adds(b,"unit"); return;
   case C_I0: sb_adds(b,"i0"); return;
   case C_I1: sb_adds(b,"i1"); return;
   case C_INEG: sb_adds(b,"(~"); prettyCore(b,e->a); sb_adds(b,")"); return;
   case C_IAND: sb_adds(b,"("); prettyCore(b,e->a); sb_adds(b," ∧ "); prettyCore(b,e->b); sb_adds(b,")"); return;
   case C_IOR: sb_adds(b,"("); prettyCore(b,e->a); sb_adds(b," ∨ "); prettyCore(b,e->b); sb_adds(b,")"); return;
   case C_APP: sb_adds(b,"("); prettyCore(b,e->a); sb_adds(b," "); prettyCore(b,e->b); sb_adds(b,")"); return;
   case C_PATHAPP: sb_adds(b,"("); prettyCore(b,e->a); sb_adds(b," @ "); prettyCore(b,e->b); sb_adds(b,")"); return;
   case C_COMP: sb_adds(b,"("); prettyCore(b,e->a); sb_adds(b," ∘ "); prettyCore(b,e->b); sb_adds(b,")"); return;
   case C_PAIR: sb_adds(b,"<"); prettyCore(b,e->a); sb_adds(b,", "); prettyCore(b,e->b); sb_adds(b,">"); return;
   case C_CASE: sb_adds(b,"case "); prettyCore(b,e->c); return;
   case C_LAM: sb_adds(b,"\\x. "); prettyCore(b,e->body); return;
   case C_PATHLAM: sb_adds(b,"<i> "); prettyCore(b,e->body); return;
   case C_REFL: sb_adds(b,"refl"); if(e->a){ sb_adds(b," "); prettyCore(b,e->a); } return;
   case C_TYPE: sb_adds(b,"type("); prettyTy(b,e->typeValue); sb_adds(b,")"); return;
   default: sb_adds(b,"?"); return;
  }
}

/* Resolve names in indices only after all theory/elaborate declarations have
   been pooled.  This also gives forward references the same checking as
   ordinary combinator references. */
static void resolveIndexCoreMode(Core *e,int line,int col,int allowFree){
  if(!e) return;
  if(e->kind==C_CONST&&e->symIdx<0){
    /* Interval endpoints are built-ins, not runtime definitions. */
    if(e->symName&&(strcmp(e->symName,"i0")==0||strcmp(e->symName,"i1")==0)) return;
    Symbol *s=e->symName?symFind(e->symName):NULL;
    if(!s){
      /* Path endpoints may be free variables of a dependent scheme.  El
         indices, in contrast, must denote declared closed constants. */
      if(allowFree) return;
      DIE(line,col,"unknown combinator '%s' in a type index",e->symName?e->symName:"?");
    }
    e->symIdx=symIndex(s);
  }
  resolveIndexCoreMode(e->a,line,col,allowFree); resolveIndexCoreMode(e->b,line,col,allowFree);
  resolveIndexCoreMode(e->c,line,col,allowFree); resolveIndexCoreMode(e->body,line,col,allowFree);
}
static void resolveIndexCore(Core *e,int line,int col){ resolveIndexCoreMode(e,line,col,0); }
static void resolveTypeIndices(Ty *t,int line,int col){
  if(!t) return;
  t=resolveTy(t); if(!t) return;
  switch(t->kind){
   case TY_EL:
     if(!t->term&&t->elName){ t->term=indexConst(t->elName,line,col); }
     resolveIndexCore(t->term,line,col); return;
   case TY_TERM: resolveIndexCore(t->term,line,col); return;
   case TY_PATH:
     resolveTypeIndices(t->a,line,col); resolveTypeIndices(t->typeA,line,col); resolveTypeIndices(t->typeB,line,col);
     resolveIndexCore(t->term,line,col); resolveIndexCore(t->termB,line,col); return;
   case TY_PROD: case TY_SUM: case TY_ARROW:
     resolveTypeIndices(t->a,line,col); resolveTypeIndices(t->b,line,col); return;
   case TY_PI:
     resolveTypeIndices(t->binderTy,line,col); resolveTypeIndices(t->body,line,col); return;
   default: return;
  }
}
static void resolveAllTypeIndices(void){
  for(int i=0;i<g_nSyms;i++) if(g_syms[i].scheme) resolveTypeIndices(g_syms[i].scheme,g_syms[i].line,g_syms[i].col);
}


/* ------------------------------------------------------- symbol building */
static int archSelected(const char *a){ return strcmp(a,g_arch)==0; }
static void checkAliasDups(void){
  for(int i=0;i<g_nAliases;i++) for(int j=i+1;j<g_nAliases;j++)
    if(strcmp(g_aliases[i].name,g_aliases[j].name)==0) die_at(g_filename,g_aliases[j].line,g_aliases[j].col,"duplicate type alias '%s'",g_aliases[j].name);
}
static const char *importModeName(int m){
  return m==IMP_PROTECTING?"protecting":(m==IMP_EXTENDING?"extending":"including");
}
static int findTheoryIndex(const char *name){
  for(int i=0;i<g_nTheories;i++) if(strcmp(g_theories[i].name,name)==0) return i;
  return -1;
}
static void checkTheoryCycleDfs(int idx,int *state){
  if(state[idx]==2) return;
  if(state[idx]==1)
    die_at(g_theories[idx].file?g_theories[idx].file:g_filename,g_theories[idx].line,1,"cyclic theory import involving '%s'",g_theories[idx].name);
  state[idx]=1;
  TheoryLayer *L=&g_theories[idx];
  for(int i=0;i<L->nImports;i++){
    int ti=findTheoryIndex(L->imports[i].name);
    if(ti<0)
      die_at(L->imports[i].file?L->imports[i].file:g_filename,L->imports[i].line,L->imports[i].col,
             "unknown theory '%s' in %s import",L->imports[i].name,importModeName(L->imports[i].mode));
    checkTheoryCycleDfs(ti,state);
  }
  state[idx]=2;
}
static int theoryDeclaresName(TheoryLayer *L,const char *name){
  for(int i=0;i<L->n;i++) if(L->defs[i].name&&strcmp(L->defs[i].name,name)==0) return 1;
  return 0;
}
static void checkTheoryImports(void){
  if(g_nTheories<=0) return;
  int *state=xmalloc(sizeof(int)*g_nTheories);
  memset(state,0,sizeof(int)*g_nTheories);
  for(int i=0;i<g_nTheories;i++) checkTheoryCycleDfs(i,state);
  free(state);
  /* Enforce Maude protecting/extending semantics: imported symbols may not
     be redefined by the importing theory (including permits overriding). */
  for(int i=0;i<g_nTheories;i++){
    TheoryLayer *L=&g_theories[i];
    for(int j=0;j<L->nImports;j++){
      TheoryImport *imp=&L->imports[j];
      if(imp->mode==IMP_INCLUDING) continue;
      int ti=findTheoryIndex(imp->name);
      if(ti<0) continue;
      TheoryLayer *T=&g_theories[ti];
      for(int k=0;k<L->n;k++){
        if(L->defs[k].name&&theoryDeclaresName(T,L->defs[k].name)){
          die_at(L->file?L->file:g_filename,L->defs[k].line,L->defs[k].col,
                 "cannot redefine '%s' from %s theory '%s' in '%s'",
                 L->defs[k].name,importModeName(imp->mode),T->name,L->name);
        }
      }
    }
  }
}
static void addTheoryDefs(void){
  for(int ti=0;ti<g_nTheories;ti++){
    TheoryLayer *L=&g_theories[ti];
    for(int i=0;i<L->n;i++){
      RawDef *d=&L->defs[i];
      TypeAST *ex=expandAliasesTop(d->type,d->line,d->col);
      long long savedLen=g_elabLen; g_elabLen=-1;
      Ty *ty=convertTypeAt(ex,d->line,d->col); g_elabLen=savedLen;
      Symbol *s=symFind(d->name);
      if(s) die_at(d->file?d->file:g_filename,d->line,d->col,"duplicate definition of '%s' (names form one flat namespace)",d->name);
      s=symNew(d->name); s->theory=xstrdup(L->name); s->hasDecl=1; s->line=d->line; s->col=d->col; s->file=d->file;
      s->scheme=ty; s->schemeVars=schemeOf(ty); s->surfBody=d->body;
    }
  }
}
static int theoryExists(const char *name){
  for(int i=0;i<g_nTheories;i++) if(strcmp(g_theories[i].name,name)==0) return 1;
  return 0;
}
static void addImplDefs(void){
  for(int ii=0;ii<g_nImpls;ii++){
    ImplLayer *L=&g_impls[ii];
    if(!archSelected(L->arch)) continue;
    if(!theoryExists(L->name)) die_at(g_filename,L->line,1,"impl for unknown theory '%s'",L->name);
    for(int i=0;i<L->n;i++){
      RawDef *d=&L->defs[i];
      if(!d->body) die_at(g_filename,d->line,d->col,"impl definition '%s' needs an asm|...| (or expression) body",d->name);
      Symbol *s=symFind(d->name);
      if(!s) die_at(g_filename,d->line,d->col,"impl defines '%s', which is not declared in any theory (or builtin)",d->name);
      if(strcmp(s->theory,L->name)!=0) die_at(g_filename,d->line,d->col,"impl '%s' for theory '%s' cannot implement '%s' declared in theory '%s'",d->name,L->name,s->name,s->theory);
      TypeAST *ex=expandAliasesTop(d->type,d->line,d->col);
      Ty *ty=convertTypeAt(ex,d->line,d->col);
      resolveTypeIndices(ty,d->line,d->col);
      if(!schemesAlphaEqual(s->scheme,ty)) die_at(g_filename,d->line,d->col,"type of impl '%s' does not match its declaration",d->name);
      if(s->surfBody) die_at(g_filename,d->line,d->col,"multiple implementations/bodies for '%s'",d->name);
      s->surfBody=d->body;
    }
  }
}
/* elaborates */
typedef struct { char *tag; TypeAST *type; int symInit,symStep,symChunk,symFinish; } ElabInfo;
static ElabInfo *g_elabInfos=NULL; static int g_nElabInfos=0,g_capElabInfos=0;
static void selectElabs(void){
  /* returns nothing; builds g_elabInfos, choosing user layers over embedded */
  for(int i=0;i<g_nElabs;i++){
    ElabLayer *L=&g_elabs[i];
    int dupUser=0,dupEmbedded=0;
    for(int j=0;j<g_nElabs;j++){ if(j==i) continue; if(strcmp(g_elabs[j].tag,L->tag)!=0) continue;
      if(!g_elabs[j].embedded&&!L->embedded) dupUser=1;
      if(!g_elabs[j].embedded&&L->embedded) dupEmbedded=1;
      if(g_elabs[j].embedded&&!L->embedded) { /* this one is user, other embedded ignored */ }
      if(g_elabs[j].embedded&&L->embedded) dupEmbedded=1;
    }
    if(dupUser) die_at(g_filename,L->line,1,"duplicate elaborate layer for tag '%s'",L->tag);
    if(dupEmbedded) continue; /* shadowed by a user layer */
    /* a user layer shadowed by nothing; embedded with user dup handled above via other iteration */
    int shadowed=0;
    if(L->embedded){ for(int j=0;j<g_nElabs;j++) if(j!=i&&!g_elabs[j].embedded&&strcmp(g_elabs[j].tag,L->tag)==0) shadowed=1; }
    if(shadowed) continue;
    ElabInfo info; memset(&info,0,sizeof info); info.tag=L->tag; info.type=L->type; info.symInit=info.symStep=info.symChunk=info.symFinish=-1;
    for(int k=0;k<L->n;k++){
      RawDef *d=&L->defs[k];
      char full[512]; snprintf(full,sizeof full,"%s.%s",L->tag,d->name);
      if(symFind(full)) die_at(g_filename,d->line,d->col,"duplicate elaborate definition '%s'",full);
      TypeAST *ex=expandAliasesTop(d->type,d->line,d->col);
      Ty *ty=convertTypeAt(ex,d->line,d->col);
      Symbol *s=symNew(full); s->scheme=ty; s->schemeVars=schemeOf(ty); s->surfBody=d->body; s->line=d->line; s->col=d->col; s->file=d->file; s->theory=xstrdup("");
      if(strcmp(d->name,"init")==0) info.symInit=symIndex(s);
      else if(strcmp(d->name,"step")==0) info.symStep=symIndex(s);
      else if(strcmp(d->name,"chunk")==0) info.symChunk=symIndex(s);
      else if(strcmp(d->name,"finish")==0) info.symFinish=symIndex(s);
    }
    if(info.symStep<0) die_at(g_filename,L->line,1,"elaborate '%s' needs a 'step' definition (init/chunk/finish are optional)",L->tag);
    PUSH(g_elabInfos,g_nElabInfos,g_capElabInfos,info);
  }
}
static ElabInfo *findElab(const char *tag){ for(int i=0;i<g_nElabInfos;i++) if(strcmp(g_elabInfos[i].tag,tag)==0) return &g_elabInfos[i]; return NULL; }

/* ------------------------------------------------ literal elaboration */
static Expr *expandExpr(Expr *e);
static Expr *expandLiteral(Expr *e){
  ElabInfo *info=findElab(e->tag);
  if(!info) DIE(e->line,e->col,"no 'elaborate %s of ...' layer for literal %s|...|",e->tag,e->tag);
  Expr *acc;
  if(info->symInit>=0) acc=mkNameE(g_syms[info->symInit].name,e->line,e->col);
  else { acc=mkExpr(SA_BITSCONST,e->line,e->col); acc->bitsN=0; acc->bitsW=0; } /* empty-bits seed supplied by the elaborator machinery */
  for(size_t i=0;i<e->rawlen;i++){
    unsigned char byte=(unsigned char)e->raw[i];
    Expr *chunk=mkExpr(SA_BITSCONST,e->line,e->col); chunk->bitsN=8; chunk->bitsW=byte;
    if(info->symChunk>=0) chunk=mkBinE(SA_COMP,mkNameE(g_syms[info->symChunk].name,e->line,e->col),chunk,e->line,e->col);
    Expr *pair=mkBinE(SA_PAIR,acc,chunk,e->line,e->col);
    acc=mkBinE(SA_COMP,mkNameE(g_syms[info->symStep].name,e->line,e->col),pair,e->line,e->col);
  }
  if(info->symFinish>=0) acc=mkBinE(SA_COMP,mkNameE(g_syms[info->symFinish].name,e->line,e->col),acc,e->line,e->col);
  /* header type with %len substituted */
  long long savedLen=g_elabLen; g_elabLen=(long long)e->rawlen;
  TypeAST *ex=expandAliasesTop(info->type,e->line,e->col);
  acc->litType=convertTypeAt(ex,e->line,e->col);
  g_elabLen=savedLen;
  acc->line=e->line; acc->col=e->col;
  return acc;
}
static Expr *expandExpr(Expr *e){
  if(!e) return NULL;
  switch(e->kind){
   case SA_LIT: return expandLiteral(e);
   case SA_NAME: case SA_ASM: case SA_BITSCONST: case SA_TYPE: return e;
   case SA_APP: { /* juxtaposition = composition in the surface language */
     Expr *r=mkExpr(SA_COMP,e->line,e->col); r->a=expandExpr(e->a); r->b=expandExpr(e->b); r->pathApp=e->pathApp; return r; }
   case SA_PAIR: case SA_CASE: case SA_COMP: case SA_IAND: case SA_IOR: {
     Expr *r=mkExpr(e->kind,e->line,e->col); r->a=expandExpr(e->a); r->b=expandExpr(e->b); r->pathApp=e->pathApp; return r; }
   case SA_INEG: {
     Expr *r=mkExpr(SA_INEG,e->line,e->col); r->a=expandExpr(e->a); return r; }
   case SA_PATHLAM: {
     Expr *r=mkExpr(SA_PATHLAM,e->line,e->col); r->name=e->name; r->a=expandExpr(e->a); return r; }
   case SA_MIXFIX: {
     Expr *r=mkExpr(SA_MIXFIX,e->line,e->col); r->name=e->name; r->nargs=e->nargs;
     r->args=xmalloc(sizeof(Expr*)*(size_t)(e->nargs>0?e->nargs:1));
     for(int i=0;i<e->nargs;i++) r->args[i]=expandExpr(e->args[i]);
     return r; }
  }
  return e;
}

/* ------------------------------------------- combinatory (pointfree) checker
 * The surface language has no binders and no lambdas: every expression is a
 * morphism in an implicit context (the domain type), built from names,
 * composition (o and juxtaposition), pairing <f,g>, case [f,g], literals and
 * asm|...|.  synthSurf(e, ctx, hint) returns the codomain type of e : ctx -> .
 * A name used as a morphism is checked against ctx; a closed function used
 * as a value (e.g. as an argument to apply/fix) is detected by head-type
 * mismatch and weakened.  Constant values (non-arrow types) are weakened
 * through the terminal morphism.  Modes are recorded for desugaring. */
enum { SM_MORPH=0, SM_VALUE=1, SM_CONST=2 };
static int g_forceSurfValue=0; /* closed-value elaboration for function arguments */
static int g_valuePairHint=0;  /* disambiguate components of a function-valued pair */
static void unifyOrDie(Ty *a,Ty *b,Core *e,const char *what);
static Ty *synthSurf(Expr *e,Ty *ctx,Ty *hint,const char *elabCtx);
static int isIntervalEndpoint(const char *name){ return name&&(strcmp(name,"i0")==0||strcmp(name,"i1")==0); }
static int isReflName(Expr *e){ return e&&e->kind==SA_NAME&&e->name&&strcmp(e->name,"refl")==0; }
static int isReflApp(Expr *e){ return e&&e->kind==SA_COMP&&!e->pathApp&&isReflName(e->a); }
typedef struct { char *name; Ty *type; int binderId; } SurfBind;
static SurfBind g_surfBinds[128]; static int g_nSurfBinds=0;
static int surfaceBindIndex(Expr *e){
  if(!e||e->kind!=SA_NAME||!e->name) return -1;
  for(int i=g_nSurfBinds-1;i>=0;i--) if(strcmp(g_surfBinds[i].name,e->name)==0) return i;
  return -1;
}
static Ty *surfaceBindType(Expr *e){ int i=surfaceBindIndex(e); return i>=0?g_surfBinds[i].type:NULL; }
static Symbol *resolveSurfName(Expr *e,const char *elabCtx){
  int bound=surfaceBindIndex(e);
  if(bound>=0){ e->symIdx=-2; e->binderId=g_surfBinds[bound].binderId; return NULL; }
  Symbol *s=NULL;
  if(elabCtx){ char full[512]; snprintf(full,sizeof full,"%s.%s",elabCtx,e->name); s=symFind(full); }
  if(!s) s=symFind(e->name);
  if(!s) DIE(e->line,e->col,"unknown combinator '%s' (no definition of this name in any loaded theory/library layer)",e->name);
  e->symIdx=symIndex(s); return s;
}

static int headCompat(Ty *a,Ty *b,int depth){
  a=resolveTy(a); b=resolveTy(b);
  if(!a||!b) return 1;
  if(a->kind==TY_VAR||b->kind==TY_VAR) return 1;
  if(a->kind!=b->kind) return 0;
  if(depth>6) return 1;
  if(a->kind==TY_PROD||a->kind==TY_SUM||a->kind==TY_ARROW) return headCompat(a->a,b->a,depth+1)&&headCompat(a->b,b->b,depth+1);
  if(a->kind==TY_PATH){
    if(!headCompat(a->a,b->a,depth+1)) return 0;
    if(a->typeA&&b->typeA&&a->typeB&&b->typeB)
      return headCompat(a->typeA,b->typeA,depth+1)&&headCompat(a->typeB,b->typeB,depth+1);
    if(a->term&&b->term&&a->termB&&b->termB)
      return coreTermsEqual(a->term,b->term)&&coreTermsEqual(a->termB,b->termB);
  }
  return 1;
}
static Ty *nameDomHint(Expr *a,const char *elabCtx){
  if(a->kind!=SA_NAME||isIntervalEndpoint(a->name)||isReflName(a)) return NULL;
  Symbol *sym=resolveSurfName(a,elabCtx);
  if(!sym) return NULL;
  Ty *T=instantiateScheme(sym->scheme,&sym->schemeVars);
  Ty *Tr=resolveTy(T);
  return Tr->kind==TY_ARROW?Tr->a:NULL;
}
static Ty *applyValueComp(Expr *e,Ty *ta,Ty *A){
  if(e->mode==SM_VALUE){
    Ty *tr=resolveTy(ta);
    if(tr->kind==TY_ARROW){
      g_errLine=e->line; g_errCol=e->col;
      if(!unifyTy(A,tr->a)){ char *sa=tyToString(A),*sd=tyToString(tr->a); DIE(e->line,e->col,"cannot compose: the value expects input type %s but gets %s",sd,sa); }
      return tr->b;
    }
    if(tr->kind==TY_PI) DIE(e->line,e->col,"cannot compose with a dependent function value here");
  }
  return ta;
}
/* --- peek: side-effect-free approximations used only to decide the
 * VALUE/MORPH reading of a composition against an arrow hint.  Fresh
 * instantiations; links made here are discarded (only head kinds read). */
static Ty *peekRes(Expr *e,Ty *ctx,Ty *hint,const char *elabCtx);
static int peekMode(Expr *e,Ty *ctx,Ty *hint,const char *elabCtx){
  switch(e->kind){
   case SA_NAME: {
     if(isIntervalEndpoint(e->name)) return SM_CONST;
     if(isReflName(e)) return SM_VALUE;
     Symbol *sym=resolveSurfName(e,elabCtx);
     if(!sym) return SM_CONST;
     Ty *T=instantiateScheme(sym->scheme,&sym->schemeVars);
     Ty *Tr=resolveTy(T);
     if(Tr->kind==TY_PI) return SM_VALUE;
     if(Tr->kind!=TY_ARROW) return SM_CONST;
     int morphOk=headCompat(Tr->a,ctx,0)&&(!hint||headCompat(Tr->b,hint,0));
     return morphOk?SM_MORPH:SM_VALUE; }
   case SA_BITSCONST: return SM_CONST;
   case SA_TYPE: return SM_VALUE;
   case SA_INEG: case SA_IAND: case SA_IOR: return SM_VALUE;
   case SA_ASM: { Ty *hr=hint?resolveTy(hint):NULL; return (hr&&hr->kind==TY_ARROW)?SM_VALUE:SM_MORPH; }
   case SA_PAIR: return SM_MORPH;
   case SA_CASE: { Ty *cr=ctx?resolveTy(ctx):NULL; return (!cr||cr->kind==TY_SUM||cr->kind==TY_VAR)?SM_MORPH:SM_VALUE; }
   case SA_PATHLAM: return SM_VALUE;
   case SA_COMP: {
     if(isReflApp(e)) return SM_VALUE;
     if(e->pathApp) return SM_VALUE;
     int bm=peekMode(e->b,ctx,NULL,elabCtx);
     if(bm!=SM_MORPH) return SM_VALUE;
     Ty *A=peekRes(e->b,ctx,NULL,elabCtx);
     int am=peekMode(e->a,A,hint,elabCtx);
     return am==SM_VALUE?SM_MORPH:am; }
   default: return SM_MORPH;
  }
}
static Ty *peekRes(Expr *e,Ty *ctx,Ty *hint,const char *elabCtx){
  switch(e->kind){
   case SA_NAME: {
     if(isIntervalEndpoint(e->name)) return tyInterval();
     if(isReflName(e)) return hint?hint:mkVarTy(newTyVar("P",0));
     Symbol *sym=resolveSurfName(e,elabCtx);
     if(!sym) return surfaceBindType(e);
     Ty *T=instantiateScheme(sym->scheme,&sym->schemeVars);
     Ty *Tr=resolveTy(T);
     if(Tr->kind==TY_PI) return T;
     if(Tr->kind!=TY_ARROW) return T;
     int morphOk=headCompat(Tr->a,ctx,0)&&(!hint||headCompat(Tr->b,hint,0));
     return morphOk?Tr->b:T; }
   case SA_BITSCONST: return mkBitsLit(e->bitsN);
   case SA_TYPE: return tyUniverse();
   case SA_INEG: case SA_IAND: case SA_IOR: return tyInterval();
   case SA_ASM: return hint?hint:mkBin(TY_ARROW,mkVarTy(newTyVar("A",0)),mkVarTy(newTyVar("B",0)));
   case SA_PAIR: {
     Ty *ha=NULL,*hb=NULL; Ty *hr=hint?resolveTy(hint):NULL;
     if(hr&&hr->kind==TY_PROD){ ha=hr->a; hb=hr->b; }
     return mkBin(TY_PROD,peekRes(e->a,ctx,ha,elabCtx),peekRes(e->b,ctx,hb,elabCtx)); }
   case SA_CASE: {
     Ty *TA=mkVarTy(newTyVar("A",0));
     Ty *hintC=NULL; Ty *hr=hint?resolveTy(hint):NULL;
     if(hr&&hr->kind==TY_ARROW) hintC=hr->b;
     return peekRes(e->a,TA,hintC,elabCtx); }
   case SA_MIXFIX: {
     Symbol *sym=resolveSurfName(e,elabCtx);
     if(!sym) DIE(e->line,e->col,"unknown mixfix combinator '%s'",e->name);
     Ty *T=instantiateScheme(sym->scheme,&sym->schemeVars);
     Ty *c=T;
     for(int i=0;i<e->nargs;i++){ Ty *cr=resolveTy(c); if(cr&&cr->kind==TY_ARROW) c=cr->b; else break; }
     return c; }
   case SA_PATHLAM: {
     Ty *hr=hint?resolveTy(hint):NULL;
     if(hr&&hr->kind==TY_PATH) return hr;
     return mkBin(TY_PATH,mkVarTy(newTyVar("A",0)),NULL); }
   case SA_COMP: {
     if(isReflApp(e)){
       Ty *hr=hint?resolveTy(hint):NULL; if(hr&&hr->kind==TY_PATH) return hr;
       return mkBin(TY_PATH,peekRes(e->b,ctx,NULL,elabCtx),NULL);
     }
     if(e->pathApp){ Ty *hr=hint?resolveTy(hint):NULL; (void)hr; return mkVarTy(newTyVar("A",0)); }
     Ty *A=peekRes(e->b,ctx,NULL,elabCtx);
     Ty *ta=peekRes(e->a,A,hint,elabCtx);
     if(peekMode(e->a,A,hint,elabCtx)==SM_VALUE){ Ty *tr=resolveTy(ta); if(tr->kind==TY_ARROW) return tr->b; }
     return ta; }
   default: return mkVarTy(newTyVar("A",0));
  }
}
static Ty *synthSurf(Expr *e,Ty *ctx,Ty *hint,const char *elabCtx){
  e->ctxTy=ctx; Ty *res=NULL;
  switch(e->kind){
   case SA_NAME: {
     if(isIntervalEndpoint(e->name)){ e->mode=SM_CONST; res=tyInterval(); break; }
     if(isReflName(e)){
       Ty *hr=hint?resolveTy(hint):NULL;
       if(!isUniversePath(hr)||!hr->typeA||!hr->typeB)
         DIE(e->line,e->col,"refl without an argument needs an expected Path U A A type");
       if(!typesDefEq(hr->typeA,hr->typeB))
         DIE(e->line,e->col,"refl requires equal type endpoints");
       e->mode=SM_VALUE; res=hr; break;
     }
     Symbol *sym=resolveSurfName(e,elabCtx);
     if(!sym){ e->mode=SM_CONST; res=surfaceBindType(e); break; }
     Ty *T=instantiateScheme(sym->scheme,&sym->schemeVars);
     Ty *Tr=resolveTy(T);
     if(g_forceSurfValue&&(Tr->kind==TY_ARROW||Tr->kind==TY_PI)){ e->mode=SM_VALUE; res=T; break; }
     if(Tr->kind!=TY_ARROW&&Tr->kind!=TY_PI){ e->mode=SM_CONST; res=T; break; }
     if(Tr->kind==TY_PI){ e->mode=SM_VALUE; res=T; break; }
     int useValue=0;
     Ty *hr=hint?resolveTy(hint):NULL;
     (void)hr;
     {
       int morphOk = headCompat(Tr->a,ctx,0) && (!hint || headCompat(Tr->b,hint,0));
       if(g_valuePairHint) morphOk=morphOk&&morphNamePossible(Tr,ctx,hint);
       useValue = !morphOk; /* closed function value used as a term */
     }
     if(useValue){ e->mode=SM_VALUE; res=T; }
     else {
       e->mode=SM_MORPH; g_errLine=e->line; g_errCol=e->col;
       if(!unifyTy(Tr->a,ctx)){ char *sa=tyToString(Tr->a),*sc=tyToString(ctx); DIE(e->line,e->col,"combinator '%s' expects input type %s, but the current context (domain) is %s",e->name,sa,sc); }
       res=Tr->b;
     }
     break; }
   case SA_TYPE: {
     TypeAST *ta=expandAliasesTop(e->typeAst,e->line,e->col);
     e->typeValue=convertTypeAt(ta,e->line,e->col); e->mode=SM_VALUE; res=tyUniverse(); break;
   }
   case SA_BITSCONST: e->mode=SM_CONST; res=mkBitsLit(e->bitsN); break;
   case SA_ASM: {
     Ty *hr=hint?resolveTy(hint):NULL;
     if(hr&&hr->kind==TY_ARROW){ e->mode=SM_VALUE; Ty *ar=mkBin(TY_ARROW,mkVarTy(newTyVar("A",0)),mkVarTy(newTyVar("B",0))); unifyOrDie(ar,hint,NULL,"asm literal"); res=ar; }
     else { e->mode=SM_MORPH; res=mkVarTy(newTyVar("B",0)); }
     break; }
   case SA_PAIR: {
     Ty *ha=NULL,*hb=NULL; Ty *hr=hint?resolveTy(hint):NULL;
     if(hr&&hr->kind==TY_PROD){ ha=hr->a; hb=hr->b; }
     if(g_forceSurfValue){
       Ty *ta=synthSurf(e->a,tyUnit(),ha,elabCtx);
       Ty *tb=synthSurf(e->b,tyUnit(),hb,elabCtx);
       e->mode=SM_VALUE; res=mkBin(TY_PROD,ta,tb); break;
     }
     int pairValueHint=0;
     if(hr&&hr->kind==TY_PROD){
       Ty *fa=resolveTy(ha), *fb=resolveTy(hb);
       pairValueHint=(fa&&fa->kind==TY_ARROW)||(fb&&fb->kind==TY_ARROW);
     }
     int savedPairHint=g_valuePairHint;
     if(pairValueHint) g_valuePairHint=1;
     Ty *ta=synthSurf(e->a,ctx,ha,elabCtx);
     Ty *tb=synthSurf(e->b,ctx,hb,elabCtx);
     g_valuePairHint=savedPairHint;
     int valuePair=pairValueHint&&
                   (e->a->mode==SM_VALUE||e->a->mode==SM_CONST)&&
                   (e->b->mode==SM_VALUE||e->b->mode==SM_CONST);
     e->mode=valuePair?SM_VALUE:SM_MORPH; res=mkBin(TY_PROD,ta,tb); break; }
   case SA_CASE: {
     Ty *TA=mkVarTy(newTyVar("A",0)), *TB=mkVarTy(newTyVar("B",0));
     Ty *hintC=NULL; Ty *hr=hint?resolveTy(hint):NULL;
     if(hr&&hr->kind==TY_ARROW){ hintC=hr->b; Ty *hd=resolveTy(hr->a); if(hd&&hd->kind==TY_SUM){ TA=hd->a; TB=hd->b; } }
     Ty *Cf=synthSurf(e->a,TA,hintC,elabCtx);
     Ty *Cg=synthSurf(e->b,TB,hintC,elabCtx);
     g_errLine=e->line; g_errCol=e->col;
     if(hintC){ if(!unifyTy(Cf,hintC)) DIE(e->line,e->col,"case branch codomain mismatch"); }
     else if(!unifyTy(Cf,Cg)){ char *sf=tyToString(Cf),*sg=tyToString(Cg); DIE(e->line,e->col,"case branches have different codomains: %s vs %s",sf,sg); }
     Ty *Cr=resolveTy(ctx);
     if(Cr->kind==TY_SUM||Cr->kind==TY_VAR){
       e->mode=SM_MORPH;
       if(!unifyTy(ctx,mkBin(TY_SUM,TA,TB))){ char *sc=tyToString(ctx); DIE(e->line,e->col,"case expects a sum input, but the current context is %s",sc); }
       res=Cf;
     } else { e->mode=SM_VALUE; res=mkBin(TY_ARROW,mkBin(TY_SUM,TA,TB),Cf); }
     break; }
   case SA_PATHLAM: {
     Ty *hr=hint?resolveTy(hint):NULL;
     if(!hr||hr->kind!=TY_PATH) DIE(e->line,e->col,"path abstraction needs an expected Path A a b type");
     if(g_nSurfBinds>=128) DIE(e->line,e->col,"too many nested path binders");
     int bid=newBinder(e->name); g_binders[bid].type=tyInterval(); e->binderId=bid;
     g_surfBinds[g_nSurfBinds].name=e->name; g_surfBinds[g_nSurfBinds].type=tyInterval();
     g_surfBinds[g_nSurfBinds].binderId=bid; g_nSurfBinds++;
     /* The body is a morphism in the interval context: t : I -> A. */
     (void)synthSurf(e->a,tyInterval(),hr->a,elabCtx);
     g_nSurfBinds--;
     e->mode=SM_VALUE; res=hr; break;
   }
   case SA_COMP: {
     if(isReflApp(e)){
       Ty *at; { int save=g_forceSurfValue; g_forceSurfValue=1; at=synthSurf(e->b,tyUnit(),NULL,elabCtx); g_forceSurfValue=save; }
       Core *idx=indexFromExpr(e->b,e->line,e->col);
       Ty *path=mkBin(TY_PATH,at,NULL); path->term=idx; path->termB=cloneCore(idx);
       if(resolveTy(at)->kind==TY_ARROW||resolveTy(at)->kind==TY_PI){ path->a=at; }
       e->mode=SM_VALUE; res=path; break;
     }
     if(e->pathApp){
       Ty *pt=synthSurf(e->a,tyUnit(),NULL,elabCtx);
       Ty *pr=resolveTy(pt);
       (void)synthSurf(e->b,tyUnit(),tyInterval(),elabCtx);
       if(pr&&pr->kind==TY_ARROW){
         if(!unifyTy(pr->a,tyInterval())) DIE(e->line,e->col,"interval function @ expects domain I");
         e->mode=SM_VALUE; res=pr->b; break;
       }
       if(!pr||pr->kind!=TY_PATH) DIE(e->line,e->col,"@ path application expects a Path value on the left");
       e->mode=SM_VALUE; res=pr->a; break;
     }
     if(g_forceSurfValue){
       Ty *ta=synthSurf(e->a,tyUnit(),NULL,elabCtx);
       Ty *tr=resolveTy(ta);
       if(!tr||tr->kind!=TY_ARROW) DIE(e->line,e->col,"closed value composition expects a function on the left");
       Ty *A=synthSurf(e->b,tyUnit(),tr->a,elabCtx);
       Ty *Ra=applyValueComp(e->a,ta,A);
       e->mode=SM_VALUE; res=Ra; break;
     }
     Ty *hr=hint?resolveTy(hint):NULL;
     Ty *A=NULL; int valueRead=0;
     if(hr&&hr->kind==TY_ARROW){
       /* Bidirectional hint: the whole composition may be a function
          value (e.g. a branch of case/cases).  Only switch to that
          reading when the ordinary morphism reading cannot fit the hint. */
       Ty *pk=peekRes(e,ctx,hint,elabCtx);
       if(!headCompat(pk,hint,0)){
         A=synthSurf(e->b,hr->a,NULL,elabCtx);
         if(e->b->mode==SM_MORPH) valueRead=1;
       }
     }
     if(valueRead){
       Ty *ta=synthSurf(e->a,A,hr->b,elabCtx);
       Ty *Ra=applyValueComp(e->a,ta,A);
       e->mode=SM_VALUE;
       res=mkBin(TY_ARROW,hr->a,Ra);
       break;
     }
     if(!A) A=synthSurf(e->b,ctx,nameDomHint(e->a,elabCtx),elabCtx);
     if(e->b->mode==SM_VALUE||e->b->mode==SM_CONST){
       /* right operand is a closed value: the composition is that value
          fed to the left operand (e.g. curry . body, fix . stepF). */
       Ty *ta=synthSurf(e->a,A,NULL,elabCtx);
       Ty *Ra=applyValueComp(e->a,ta,A);
       e->mode=SM_VALUE; res=Ra;
       Ty *Rr=resolveTy(Ra);
       if(Rr->kind==TY_ARROW){
         int valueFits = hint && headCompat(Ra,hint,0);
         if(!valueFits && headCompat(Rr->a,ctx,0)){
           g_errLine=e->line; g_errCol=e->col;
           if(unifyTy(ctx,Rr->a)){ e->mode=SM_MORPH; res=Rr->b; }
         }
       }
     } else {
       Ty *ta=synthSurf(e->a,A,hint,elabCtx);
       res=applyValueComp(e->a,ta,A);
       e->mode=SM_MORPH;
     }
     break; }
   case SA_MIXFIX: {
     Symbol *sym=resolveSurfName(e,elabCtx);
     if(!sym) DIE(e->line,e->col,"unknown mixfix combinator '%s'",e->name);
     Ty *T=instantiateScheme(sym->scheme,&sym->schemeVars);
     Ty *cur=T;
     for(int i=0;i<e->nargs;i++){
       Ty *cr=resolveTy(cur);
       if(!cr||cr->kind!=TY_ARROW){ char *st=tyToString(T); DIE(e->line,e->col,"mixfix combinator '%s' does not take %d arguments: its type %s is not a chain of %d arrows",e->name,e->nargs,st,e->nargs); }
       synthSurf(e->args[i],ctx,cr->a,elabCtx);
       cur=cr->b;
     }
     e->mode=SM_MORPH; res=cur; break; }
   default:
     DIE(e->line,e->col,"internal: unexpected surface node kind=%d (yuta has no lambdas/binders)",e->kind);
  }
  e->resTy=res;
  if(hint&&res){
    Ty *hr2=resolveTy(hint);
    if(hr2->kind!=TY_VAR){
      g_errLine=e->line; g_errCol=e->col;
      if(!unifyTy(res,hint)){ char *sr=tyToString(res),*sh=tyToString(hint); DIE(e->line,e->col,"type mismatch: expected %s (from the surrounding context), got %s",sh,sr); }
    } else if(!unifyTy(res,hint)){ char *sr=tyToString(res),*sh=tyToString(hint); DIE(e->line,e->col,"type mismatch: expected %s, got %s",sh,sr); }
  }
  if(e->litType){
    g_errLine=e->line; g_errCol=e->col;
    if(!unifyTy(res,e->litType)){ char *sr=tyToString(res),*sl=tyToString(e->litType); DIE(e->line,e->col,"elaborated literal has type %s, expected %s (from its elaborate layer)",sr,sl); }
  }
  return res;
}
static void checkSurf(Expr *e,Ty *ctx,Ty *exp,const char *elabCtx){
  Ty *t=synthSurf(e,ctx,exp,elabCtx);
  g_errLine=e->line; g_errCol=e->col;
  if(!unifyTy(t,exp)){ char *st=tyToString(t),*se=tyToString(exp); DIE(e->line,e->col,"type mismatch: expected %s, got %s",se,st); }
}
static void surfaceCheckAll(void){
  for(int i=0;i<g_nSyms;i++){
    Symbol *s=&g_syms[i]; if(!s->surfBody) continue;
    g_filename=s->file?s->file:g_filename;
    char elabTmp[256]; const char *elabCtx=NULL;
    const char *dot=strchr(s->name,'.');
    if(dot&&dot!=s->name){ size_t l=(size_t)(dot-s->name); if(l>=sizeof elabTmp) l=sizeof elabTmp-1; memcpy(elabTmp,s->name,l); elabTmp[l]=0; elabCtx=elabTmp; }
    Ty *exp=rigidifyScheme(s->scheme,&s->schemeVars);
    Ty *er=resolveTy(exp);
    if(er->kind==TY_ARROW) checkSurf(s->surfBody,er->a,er->b,elabCtx);
    else if(er->kind==TY_PI) checkSurf(s->surfBody,er->binderTy,er->body,elabCtx);
    else checkSurf(s->surfBody,tyUnit(),exp,elabCtx);
  }
  if(g_mainExpr){ if(g_mainFile) g_filename=g_mainFile; Ty *R=mkVarTy(newTyVar("R",0)); checkSurf(g_mainExpr,tyUnit(),R,NULL); }
}

/* Desugaring pointfree surface terms to the core calculus.  Core lambdas
 * created here are a compilation artefact (closure conversion of curry);
 * they are not part of the source language. */
static Core *finCore(Core *r,Expr *e){ if(r&&e&&e->litType) r->litType=e->litType; return r; }
static Core *mkLamWith(int bid,Core *body,Expr *e){
  Core *lam=mkCore(C_LAM,e->line,e->col);
  lam->nb=1; lam->binderIds=xmalloc(sizeof(int)); lam->binderIds[0]=bid;
  Pattern *pat=xmalloc(sizeof *pat); memset(pat,0,sizeof *pat); pat->name="%ctx"; lam->pat=pat;
  lam->patSteps=xmalloc(sizeof(int*)); lam->patSteps[0]=xmalloc(sizeof(int));
  lam->patStepsLen=xmalloc(sizeof(int)); lam->patStepsLen[0]=0;
  lam->body=body; return lam;
}
static Core *mkVarCore(int bid,Expr *e){ Core *v=mkCore(C_VAR,e->line,e->col); v->binderId=bid; return v; }
static Core *desugarFun(Expr *e);
static Core *desugarValue(Expr *e);
static Core *desugarPathLam(Expr *e);
static Core *desugarPathApp(Expr *e);
static Core *desugarRefl(Expr *e);
static int constLike(Expr *e){
  if(e->mode==SM_CONST) return 1;
  if(e->mode==SM_VALUE&&e->resTy){ Ty *t=resolveTy(e->resTy); return t->kind!=TY_ARROW&&t->kind!=TY_PI; }
  return 0;
}
static Core *desugarApp(Expr *e,Core *ctx){
  if(isReflName(e)||isReflApp(e)) return desugarRefl(e);
  if(e->mode==SM_VALUE||e->mode==SM_CONST) return finCore(desugarValue(e),e);
  Core *r=NULL;
  switch(e->kind){
   case SA_NAME: {
     if(isIntervalEndpoint(e->name)){ r=mkCore(strcmp(e->name,"i0")==0?C_I0:C_I1,e->line,e->col); break; }
     Core *f=mkCore(C_CONST,e->line,e->col); f->symIdx=e->symIdx; Core *app=mkCore(C_APP,e->line,e->col); app->a=f; app->b=ctx; r=app; break; }
   case SA_ASM: { Core *f=mkCore(C_ASM,e->line,e->col); f->asmText=xstrdup(e->asmText?e->asmText:""); Core *app=mkCore(C_APP,e->line,e->col); app->a=f; app->b=ctx; r=app; break; }
   case SA_BITSCONST: { Core *c=mkCore(C_BITSCONST,e->line,e->col); c->bitsN=e->bitsN; c->bitsW=e->bitsW; r=c; break; }
   case SA_COMP: {
     if(isReflApp(e)){ r=desugarRefl(e); break; }
     if(e->pathApp){ r=desugarPathApp(e); break; }
     if(constLike(e->a)){ r=desugarValue(e->a); break; }
     if(e->b->mode==SM_VALUE||e->b->mode==SM_CONST){
       Core *v=mkCore(C_APP,e->line,e->col); v->a=desugarFun(e->a); v->b=desugarValue(e->b);
       Core *app=mkCore(C_APP,e->line,e->col); app->a=v; app->b=ctx; r=app;
     } else { Core *app=mkCore(C_APP,e->line,e->col); app->a=desugarFun(e->a); app->b=desugarApp(e->b,ctx); r=app; }
     break; }
   case SA_PAIR: { Core *pr=mkCore(C_PAIR,e->line,e->col); pr->a=desugarApp(e->a,ctx); pr->b=desugarApp(e->b,ctx); r=pr; break; }
   case SA_CASE: { Core *app=mkCore(C_APP,e->line,e->col); app->a=desugarFun(e); app->b=ctx; r=app; break; }
   case SA_MIXFIX: {
     Core *r2=mkCore(C_CONST,e->line,e->col); r2->symIdx=e->symIdx;
     for(int i=0;i<e->nargs;i++){ Core *app=mkCore(C_APP,e->line,e->col); app->a=r2; app->b=desugarApp(e->args[i],ctx); r2=app; }
     r=r2; break; }
   case SA_PATHLAM: r=desugarPathLam(e); break;
   default: DIE(e->line,e->col,"internal: bad surface node in desugarApp"); break;
  }
  return finCore(r,e);
}
static Core *desugarRefl(Expr *e){
  Core *r=mkCore(C_REFL,e->line,e->col);
  if(isReflName(e)){
    /* Universe reflexivity is determined by the expected Path U A A. */
    r->a=NULL; r->type=e->resTy;
    return finCore(r,e);
  }
  if(e->b->mode==SM_VALUE||e->b->mode==SM_CONST) r->a=desugarValue(e->b);
  else r->a=desugarFun(e->b);
  r->type=e->resTy;
  return finCore(r,e);
}
static Core *desugarPathLam(Expr *e){
  int bid=e->binderId;
  if(bid<0){ bid=newBinder(e->name); g_binders[bid].type=tyInterval(); e->binderId=bid; }
  Core *arg=mkVarCore(bid,e);
  Core *body=desugarApp(e->a,arg);
  Core *fun=mkLamWith(bid,body,e);
  Core *lam=mkCore(C_PATHLAM,e->line,e->col);
  lam->body=fun; lam->type=e->resTy;
  return finCore(lam,e);
}
static Core *desugarPathApp(Expr *e){
  Core *r=mkCore(C_PATHAPP,e->line,e->col);
  r->a=desugarValue(e->a); r->b=desugarValue(e->b); r->type=e->resTy;
  return finCore(r,e);
}
static Core *desugarValue(Expr *e){
  if(e->symIdx==-2){ Core *v=mkCore(C_VAR,e->line,e->col); v->binderId=e->binderId; return finCore(v,e); }
  if(e->kind==SA_NAME&&isIntervalEndpoint(e->name)) return finCore(mkCore(strcmp(e->name,"i0")==0?C_I0:C_I1,e->line,e->col),e);
  if(isReflName(e)||isReflApp(e)) return desugarRefl(e);
  if(e->kind==SA_PATHLAM) return desugarPathLam(e);
  if(e->kind==SA_COMP&&e->pathApp) return desugarPathApp(e);
  if(e->kind==SA_PAIR){
    Core *pr=mkCore(C_PAIR,e->line,e->col);
    pr->a=desugarValue(e->a); pr->b=desugarValue(e->b);
    return finCore(pr,e);
  }
  if(e->kind==SA_NAME){ Core *c=mkCore(C_CONST,e->line,e->col); c->symIdx=e->symIdx; c->symName=xstrdup(e->name); return finCore(c,e); }
  if(e->kind==SA_BITSCONST){ Core *c=mkCore(C_BITSCONST,e->line,e->col); c->bitsN=e->bitsN; c->bitsW=e->bitsW; return finCore(c,e); }
  if(e->kind==SA_TYPE) return finCore(makeTypeValue(e->typeValue,e->line,e->col),e);
  return desugarFun(e);
}
static Core *desugarFun(Expr *e){
  Core *r=NULL;
  if(e->symIdx==-2){
    int bid=newBinder(e->name); g_binders[bid].type=tyInterval();
    return finCore(mkLamWith(bid,mkVarCore(bid,e),e),e);
  }
  if(isReflName(e)||isReflApp(e)) return desugarRefl(e);
  if(e->mode==SM_CONST&&(e->kind==SA_NAME||e->kind==SA_BITSCONST)){
    int bid=newBinder("%ctx");
    return finCore(mkLamWith(bid,desugarValue(e),e),e);
  }
  switch(e->kind){
   case SA_NAME: {
     if(isIntervalEndpoint(e->name)){ r=mkCore(strcmp(e->name,"i0")==0?C_I0:C_I1,e->line,e->col); break; }
     Core *c=mkCore(C_CONST,e->line,e->col); c->symIdx=e->symIdx; c->symName=xstrdup(e->name); r=c; break; }
   case SA_BITSCONST: { Core *c=mkCore(C_BITSCONST,e->line,e->col); c->bitsN=e->bitsN; c->bitsW=e->bitsW; r=c; break; }
   case SA_INEG: { Core *r=mkCore(C_INEG,e->line,e->col); r->a=desugarValue(e->a); return finCore(r,e); }
   case SA_IAND: { Core *r=mkCore(C_IAND,e->line,e->col); r->a=desugarValue(e->a); r->b=desugarValue(e->b); return finCore(r,e); }
   case SA_IOR:  { Core *r=mkCore(C_IOR,e->line,e->col);  r->a=desugarValue(e->a); r->b=desugarValue(e->b); return finCore(r,e); }
   case SA_TYPE: { int bid=newBinder("%ctx"); r=mkLamWith(bid,desugarValue(e),e); break; }
   case SA_ASM: { Core *c=mkCore(C_ASM,e->line,e->col); c->asmText=xstrdup(e->asmText?e->asmText:""); r=c; break; }
   case SA_COMP: {
     if(isReflApp(e)){ r=desugarRefl(e); break; }
     if(e->pathApp){ r=desugarPathApp(e); break; }
     if(constLike(e->a)){ int bid=newBinder("%ctx"); r=mkLamWith(bid,desugarValue(e->a),e); break; }
     if(e->b->mode==SM_VALUE||e->b->mode==SM_CONST){
       Core *app=mkCore(C_APP,e->line,e->col); app->a=desugarFun(e->a); app->b=desugarValue(e->b); r=app;
     } else { int bid=newBinder("%ctx"); Core *inner=mkCore(C_APP,e->line,e->col); inner->a=desugarFun(e->b); inner->b=mkVarCore(bid,e); Core *outer=mkCore(C_APP,e->line,e->col); outer->a=desugarFun(e->a); outer->b=inner; r=mkLamWith(bid,outer,e); }
     break; }
   case SA_PAIR: { int bid=newBinder("%ctx"); Core *pr=mkCore(C_PAIR,e->line,e->col); pr->a=desugarApp(e->a,mkVarCore(bid,e)); pr->b=desugarApp(e->b,mkVarCore(bid,e)); r=mkLamWith(bid,pr,e); break; }
   case SA_MIXFIX: { int bid=newBinder("%ctx"); Core *r2=mkCore(C_CONST,e->line,e->col); r2->symIdx=e->symIdx;
     for(int i=0;i<e->nargs;i++){ Core *app=mkCore(C_APP,e->line,e->col); app->a=r2; app->b=desugarApp(e->args[i],mkVarCore(bid,e)); r2=app; }
     r=mkLamWith(bid,r2,e); break; }
   case SA_CASE: { int bid=newBinder("%sum"); Core *cs=mkCore(C_CASE,e->line,e->col); cs->a=desugarFun(e->a); cs->b=desugarFun(e->b); cs->c=mkVarCore(bid,e); r=mkLamWith(bid,cs,e); break; }
   case SA_PATHLAM: r=desugarPathLam(e); break;
   default: DIE(e->line,e->col,"internal: bad surface node in desugarFun"); break;
  }
  return finCore(r,e);
}
static void desugarAll(void){
  for(int i=0;i<g_nSyms;i++){
    Symbol *s=&g_syms[i]; if(!s->surfBody) continue;
    if(s->file) g_filename=s->file;
    Ty *st=resolveTy(s->scheme);
    if(st->kind==TY_ARROW||st->kind==TY_PI){
      if(s->surfBody->mode==SM_VALUE){
        Ty *rt=s->surfBody->resTy?resolveTy(s->surfBody->resTy):NULL;
        if(rt&&(rt->kind==TY_ARROW||rt->kind==TY_PI)&&headCompat(rt,st,0)) s->coreBody=desugarValue(s->surfBody);
        else { int bid=newBinder("%ctx"); s->coreBody=mkLamWith(bid,desugarValue(s->surfBody),s->surfBody); }
      } else s->coreBody=desugarFun(s->surfBody);
    }
    else { Core *u=mkCore(C_UNIT,s->line,s->col); s->coreBody=desugarApp(s->surfBody,u); }
    if(s->surfBody->litType&&s->coreBody&&!s->coreBody->litType) s->coreBody->litType=s->surfBody->litType;
  }
  if(g_mainExpr){
    if(g_mainFile) g_filename=g_mainFile;
    Symbol *ms=symNew("__main"); ms->line=g_mainLine; ms->col=g_mainCol; ms->file=g_mainFile?g_mainFile:g_filename;
    ms->coreBody=desugarFun(g_mainExpr); ms->surfBody=g_mainExpr; ms->hasDecl=1; ms->theory=xstrdup("");
    ms->scheme=mkBin(TY_ARROW,tyUnit(),mkVarTy(newTyVar("R",0))); ms->schemeVars=schemeOf(ms->scheme);
  }
}

/* ------------------------------------------------------------ type checker */
static Ty *synthCore(Core *e);
static void checkCore(Core *e,Ty *expected);
static void unifyOrDie(Ty *a,Ty *b,Core *e,const char *what){
  g_errLine=e?e->line:1; g_errCol=e?e->col:1;
  if(!unifyTy(a,b)){
    char *sa=tyToString(a), *sb=tyToString(b);
    if(e) DIE(e->line,e->col,"type mismatch (%s): expected %s, got %s",what,sb,sa);
    else die_at(g_filename,1,1,"type mismatch (%s): expected %s, got %s",what,sb,sa);
  }
}
static Ty *patternType(Pattern *p,int *idx,Ty **binderTys){
  if(!p->isPair) return binderTys[(*idx)++];
  Ty *l=patternType(p->l,idx,binderTys);
  Ty *r=patternType(p->r,idx,binderTys);
  return mkBin(TY_PROD,l,r);
}
static int natOccursInTy(NatVar *v,Ty *t){
  t=resolveTy(t); if(!t) return 0;
  switch(t->kind){
   case TY_BITS: { Aff a=affineOf(t->nat); return affHasVar(&a,v); }
   case TY_PROD: case TY_SUM: case TY_ARROW: return natOccursInTy(v,t->a)||natOccursInTy(v,t->b);
   case TY_PATH: return natOccursInTy(v,t->a)||natOccursInTy(v,t->typeA)||natOccursInTy(v,t->typeB);
   case TY_PI: return natOccursInTy(v,t->body);
   default: {
     /* inlet tag: not nat */
     return 0; }
  }
}
static int tagOccursInTy(TagVar *v,Ty *t){
  t=resolveTy(t); if(!t) return 0;
  switch(t->kind){
   case TY_INLET: case TY_OUTLET: { TagExpr *e=resolveTag(t->tag); return e&&e->kind==TK_TAGVAR&&e->var==v; }
   case TY_PROD: case TY_SUM: case TY_ARROW: return tagOccursInTy(v,t->a)||tagOccursInTy(v,t->b);
   case TY_PATH: return tagOccursInTy(v,t->a)||tagOccursInTy(v,t->typeA)||tagOccursInTy(v,t->typeB);
   case TY_PI: return tagOccursInTy(v,t->body);
   default: return 0;
  }
}
static Ty *synthLam(Core *e){ static long cntL=0; if(getenv("YUTA_DEBUG")&&++cntL%100000==0) fprintf(stderr,"[synthLam %ld]\n",cntL);
  int idx=0; Ty **bt=xmalloc(sizeof(Ty*)*(e->nb?e->nb:1));
  for(int i=0;i<e->nb;i++){ bt[i]=g_binders[e->binderIds[i]].type; if(!bt[i]){ bt[i]=mkVarTy(newTyVar("A",0)); g_binders[e->binderIds[i]].type=bt[i]; } g_binders[e->binderIds[i]].isNat=0; g_binders[e->binderIds[i]].isTag=0; }
  Ty *dom=patternType(e->pat,&idx,bt);
  Ty *bodyTy=synthCore(e->body);
  e->type=NULL;
  if(e->nb==1&&e->pat&&!e->pat->isPair){
    BinderInfo *bi=&g_binders[e->binderIds[0]];
    if(bi->nat&&natOccursInTy(bi->nat,bodyTy)&&!natOccursInTy(bi->nat,dom)){
      /* check binder nat var itself not linked away to a closed nat */
      NatVar *nv=bi->nat; int linkedClosed=0;
      if(nv->link){ Aff a=affineOf(mkNatVarE(nv)); if(a.n==0) linkedClosed=1; }
      if(!linkedClosed){
        bi->isNat=1; bi->type=tyNatSort();
        Ty *pi=mkTy(TY_PI); pi->binderTy=tyNatSort(); pi->piNat=nv; pi->body=bodyTy;
        e->type=pi; return pi;
      }
    }
    if(bi->tag&&tagOccursInTy(bi->tag,bodyTy)&&!tagOccursInTy(bi->tag,dom)){
      if(!bi->tag->link){
        bi->isTag=1; bi->type=tyTagSort();
        Ty *pi=mkTy(TY_PI); pi->binderTy=tyTagSort(); pi->piTag=bi->tag; pi->body=bodyTy;
        e->type=pi; return pi;
      }
    }
  } else {
    /* multi-binder: dependent nat/tag leaf use is unsupported */
    for(int i=0;i<e->nb;i++){
      BinderInfo *bi=&g_binders[e->binderIds[i]];
      if((bi->nat&&natOccursInTy(bi->nat,bodyTy))||(bi->tag&&tagOccursInTy(bi->tag,bodyTy)))
        DIE(e->line,e->col,"dependent binder '%s' inside a pattern is not supported; use nested \\x. binders",bi->name);
    }
  }
  Ty *r=mkBin(TY_ARROW,dom,bodyTy); e->type=r; return r;
}
static void checkLam(Core *e,Ty *expected){
  Ty *exp=resolveTy(expected);
  if(exp->kind==TY_PI&&e->nb==1&&e->pat&&!e->pat->isPair){
    BinderInfo *bi=&g_binders[e->binderIds[0]];
    if(exp->piNat){
      bi->nat=exp->piNat; bi->isNat=1; bi->type=tyNatSort();
      checkCore(e->body,exp->body); e->type=expected; return;
    }
    if(exp->piTag){
      bi->tag=exp->piTag; bi->isTag=1; bi->type=tyTagSort();
      checkCore(e->body,exp->body); e->type=expected; return;
    }
    bi->type=exp->binderTy;
    checkCore(e->body,exp->body); e->type=expected; return;
  }
  if(exp->kind==TY_ARROW){
    int idx=0; Ty **bt=xmalloc(sizeof(Ty*)*(e->nb?e->nb:1));
    for(int i=0;i<e->nb;i++){
      bt[i]=g_binders[e->binderIds[i]].type;
      if(!bt[i]){ bt[i]=mkVarTy(newTyVar("A",0)); g_binders[e->binderIds[i]].type=bt[i]; }
    }
    Ty *dom=patternType(e->pat,&idx,bt);
    unifyOrDie(dom,exp->a,e,"lambda pattern");
    checkCore(e->body,exp->b); e->type=expected; return;
  }
  if(exp->kind==TY_VAR&&!exp->var->rigid){
    Ty *t=synthLam(e); unifyOrDie(t,expected,e,"lambda"); e->type=expected; return;
  }
  char *sa=tyToString(expected); DIE(e->line,e->col,"lambda does not have expected type %s",sa);
}
static Core *pathBoundaryApp(Core *body,int endpoint,Core *src){
  Core *app=mkCore(C_APP,src->line,src->col);
  app->a=body; app->b=mkCore(endpoint?C_I1:C_I0,src->line,src->col); return app;
}
static void checkPathLam(Core *e,Ty *expected){
  Ty *exp=resolveTy(expected);
  if(!exp||exp->kind!=TY_PATH) DIE(e->line,e->col,"path abstraction does not have a Path type");
  Ty *fun=mkBin(TY_ARROW,tyInterval(),exp->a);
  checkCore(e->body,fun);
  Core *left=pathBoundaryApp(e->body,0,e), *right=pathBoundaryApp(e->body,1,e);
  if(isUniversePath(exp)){
    Core *nl=normaliseCore(left), *nr=normaliseCore(right);
    if(!nl||nl->kind!=C_TYPE||!nr||nr->kind!=C_TYPE)
      DIE(e->line,e->col,"universe path body must compute to type values at both endpoints");
    if(exp->typeA||exp->typeB){
      if(!exp->typeA||!exp->typeB) DIE(e->line,e->col,"incomplete universe path endpoints");
      unifyOrDie(nl->typeValue,exp->typeA,nl,"universe path left endpoint");
      unifyOrDie(nr->typeValue,exp->typeB,nr,"universe path right endpoint");
    } else {
      exp->typeA=nl->typeValue; exp->typeB=nr->typeValue;
    }
    e->type=expected; return;
  }
  if(exp->term&&exp->termB){
    Core *nl=normaliseCore(left), *nr=normaliseCore(right);
    if(!coreTermsEqual(nl,exp->term)||!coreTermsEqual(nr,exp->termB)){
      StrBuf lb,rb,el,er; sb_init(&lb); sb_init(&rb); sb_init(&el); sb_init(&er);
      prettyCore(&lb,nl); prettyCore(&rb,nr); prettyCore(&el,exp->term); prettyCore(&er,exp->termB);
      DIE(e->line,e->col,"path boundary mismatch: got %s and %s, expected %s and %s",lb.s,rb.s,el.s,er.s);
    }
  } else if(exp->term||exp->termB) {
    DIE(e->line,e->col,"incomplete path endpoints");
  } else {
    /* The old Path A spelling is an open path type.  Once a path abstraction
       is checked, record its computed endpoints for subsequent unification. */
    exp->term=normaliseCore(left); exp->termB=normaliseCore(right);
  }
  e->type=expected;
}
static Ty *synthCore(Core *e){
  Ty *r=NULL;
  switch(e->kind){
   case C_VAR: {
     BinderInfo *bi=&g_binders[e->binderId];
     r=bi->isNat?tyNatSort():(bi->isTag?tyTagSort():(bi->type?bi->type:mkVarTy(newTyVar("?",0))));
     break; }
   case C_CONST: {
     Symbol *s=&g_syms[e->symIdx];
     r=instantiateScheme(s->scheme,&s->schemeVars);
     break; }
   case C_ASM: r=mkBin(TY_ARROW,mkVarTy(newTyVar("A",0)),mkVarTy(newTyVar("B",0))); break;
   case C_BITSCONST: r=mkBitsLit(e->bitsN); break;
   case C_UNIT: r=tyUnit(); break;
   case C_I0: case C_I1: r=tyInterval(); break;
   case C_INEG: {
     Ty *at=synthCore(e->a);
     unifyOrDie(at,tyInterval(),e->a,"interval negation");
     r=tyInterval(); break;
   }
   case C_IAND: case C_IOR: {
     Ty *at=synthCore(e->a), *bt=synthCore(e->b);
     unifyOrDie(at,tyInterval(),e->a,"interval operation");
     unifyOrDie(bt,tyInterval(),e->b,"interval operation");
     r=tyInterval(); break;
   }
   case C_TYPE: r=tyUniverse(); break;
   case C_LAM: r=synthLam(e); break;
   case C_PATHLAM: {
     if(e->type){ checkPathLam(e,e->type); r=e->type; }
     else {
       Ty *bt=synthCore(e->body), *br=resolveTy(bt);
       if(!br||br->kind!=TY_ARROW) DIE(e->line,e->col,"path body must have type I -> A");
       unifyOrDie(br->a,tyInterval(),e->body,"path domain");
       Ty *path=mkBin(TY_PATH,br->b,NULL); checkPathLam(e,path); r=path;
     }
     break; }
   case C_PATHAPP: {
     Ty *ft=synthCore(e->a), *at=synthCore(e->b), *fr=resolveTy(ft);
     unifyOrDie(at,tyInterval(),e->b,"interval application");
     if(fr&&fr->kind==TY_ARROW){ r=fr->b; break; }
     if(!fr||fr->kind!=TY_PATH) DIE(e->line,e->col,"@ expects a path or an interval function on the left");
     r=fr->a; break; }
   case C_REFL: {
     Ty *at=e->a?synthCore(e->a):NULL;
     if(e->type){
       Ty *pr=resolveTy(e->type);
       if(!pr||pr->kind!=TY_PATH) DIE(e->line,e->col,"refl does not have a Path type");
       if(isUniversePath(pr)){
         if(e->a) DIE(e->line,e->col,"universe refl takes no term argument");
         if(!pr->typeA||!pr->typeB) DIE(e->line,e->col,"universe refl needs two type endpoints");
         if(!typesDefEq(pr->typeA,pr->typeB)) DIE(e->line,e->col,"refl requires equal type endpoints");
       } else {
         if(!at) DIE(e->line,e->col,"term refl needs an argument");
         unifyOrDie(at,pr->a,e->a,"refl argument");
         if(pr->term&&pr->termB){
           Core *arg=normaliseCore(e->a);
           if(!coreTermsEqual(arg,pr->term)||!coreTermsEqual(arg,pr->termB))
             DIE(e->line,e->col,"refl endpoints must both be its argument");
         }
       }
       r=e->type;
     } else {
       if(!at) DIE(e->line,e->col,"refl needs an argument or an expected universe path type");
       Ty *path=mkBin(TY_PATH,at,NULL); path->term=cloneCore(e->a); path->termB=cloneCore(e->a); r=path;
     }
     break; }
   case C_APP: {
     Ty *ft=synthCore(e->a);
     Ty *at=synthCore(e->b);
     Ty *fr=resolveTy(ft);
     if(fr->kind==TY_PATH){ unifyOrDie(at,tyInterval(),e->b,"path application"); r=fr->a; break; }
     if(fr->kind==TY_PI){
       if(fr->piNat&&e->b->kind==C_VAR&&g_binders[e->b->binderId].isNat){
         CloneCtx c; memset(&c,0,sizeof c); c.piRigid=1;
         mapPut(&c.nat,fr->piNat,g_binders[e->b->binderId].nat);
         r=cloneTy(&c,fr->body); break;
       }
       if(fr->piTag&&e->b->kind==C_VAR&&g_binders[e->b->binderId].isTag){
         CloneCtx c; memset(&c,0,sizeof c); c.piRigid=1;
         mapPut(&c.tag,fr->piTag,g_binders[e->b->binderId].tag);
         r=cloneTy(&c,fr->body); break;
       }
       if(fr->piNat||fr->piTag) DIE(e->b->line,e->b->col,"dependent argument must be a binder variable of nat/tag sort");
       /* ordinary pi: unify binder with argument, substitute binder var if any */
       unifyOrDie(at,fr->binderTy,e,"dependent application");
       CloneCtx c; memset(&c,0,sizeof c); c.piRigid=1;
       Ty *bt=resolveTy(fr->binderTy);
       if(bt&&bt->kind==TY_VAR){
         /* substitute occurrences of binder var in body by the argument type */
         c.tySubstSrc.src=xmalloc(sizeof(void*)); c.tySubstSrc.dst=NULL; c.tySubstSrc.n=1; c.tySubstSrc.src[0]=bt->var;
         c.tySubstDst=xmalloc(sizeof(Ty*)); c.tySubstDst[0]=at; c.nTySubst=1;
       }
       r=cloneTy(&c,fr->body); break;
     }
     if(fr->kind==TY_VAR&&!fr->var->rigid){ Ty *res=mkVarTy(newTyVar("?",0)); unifyOrDie(ft,mkBin(TY_ARROW,at,res),e,"application"); r=res; break; }
     if(fr->kind==TY_ARROW){ unifyOrDie(at,fr->a,e->b,"function argument"); r=fr->b; break; }
     { char *sf=tyToString(ft); DIE(e->line,e->col,"not a function type: %s",sf); }
     break; }
   case C_PAIR: { Ty *a=synthCore(e->a), *b=synthCore(e->b); r=mkBin(TY_PROD,a,b); break; }
   case C_CASE: {
     Ty *st=synthCore(e->c); Ty *sr=resolveTy(st);
     Ty *A=mkVarTy(newTyVar("A",0)), *B=mkVarTy(newTyVar("B",0)), *C=mkVarTy(newTyVar("C",0));
     if(sr->kind==TY_VAR&&!sr->var->rigid) { unifyOrDie(st,mkBin(TY_SUM,A,B),e,"case scrutinee"); }
     else if(sr->kind==TY_SUM){ A=sr->a; B=sr->b; }
     else { char *ss=tyToString(st); DIE(e->c->line,e->c->col,"case scrutinee must be a sum type, got %s",ss); }
     Ty *ft=synthCore(e->a); unifyOrDie(ft,mkBin(TY_ARROW,A,C),e->a,"case branch");
     Ty *gt=synthCore(e->b); unifyOrDie(gt,mkBin(TY_ARROW,B,C),e->b,"case branch");
     r=C; break; }
  }
  e->type=r;
  if(e->litType&&e->kind!=C_LAM) unifyOrDie(r,e->litType,e,"elaborated literal");
  return r;
}
static void checkCore(Core *e,Ty *expected){
  if(e->kind==C_LAM){ checkLam(e,expected); return; }
  if(e->kind==C_PATHLAM){ checkPathLam(e,expected); return; }
  if(e->kind==C_REFL){
    Ty *pr=resolveTy(expected);
    if(!pr||pr->kind!=TY_PATH) DIE(e->line,e->col,"refl does not have a Path type");
    if(isUniversePath(pr)){
      if(e->a) DIE(e->line,e->col,"universe refl takes no term argument");
      if(!pr->typeA||!pr->typeB) DIE(e->line,e->col,"universe refl needs two type endpoints");
      if(!typesDefEq(pr->typeA,pr->typeB)) DIE(e->line,e->col,"refl requires equal type endpoints");
    } else {
      if(!e->a) DIE(e->line,e->col,"term refl needs an argument");
      Ty *at=synthCore(e->a); unifyOrDie(at,pr->a,e->a,"refl argument");
      if(pr->term&&pr->termB){
        Core *arg=normaliseCore(e->a);
        if(!coreTermsEqual(arg,pr->term)||!coreTermsEqual(arg,pr->termB))
          DIE(e->line,e->col,"refl endpoints must both be its argument");
      }
    }
    e->type=expected; return;
  }
  Ty *t=synthCore(e);
  unifyOrDie(t,expected,e,"definition");
}
static void typecheckAll(void){
  for(int i=0;i<g_nSyms;i++){
    Symbol *s=&g_syms[i]; if(!s->coreBody) continue;
    if(strcmp(s->name,"__main")==0) continue;
    Ty *exp=rigidifyScheme(s->scheme,&s->schemeVars);
    if(s->file) g_filename=s->file;
    g_errLine=s->line; g_errCol=s->col;
    if(getenv("YUTA_DEBUG")) fprintf(stderr,"[check] %s\n",s->name);
    { Ty *er0=resolveTy(exp); if(s->surfBody->litType&&er0->kind!=TY_ARROW&&er0->kind!=TY_PI) unifyOrDie(exp,s->surfBody->litType,s->coreBody,"definition"); }
    checkCore(s->coreBody,exp);
    if(getenv("YUTA_DEBUG")) fprintf(stderr,"[ok] %s\n",s->name);
  }
  Symbol *ms=symFind("__main");
  if(!ms||!ms->coreBody) die_at(g_mainFile?g_mainFile:g_filename,g_mainLine,g_mainCol,"missing 'main is ...' layer");
  Ty *R=mkVarTy(newTyVar("R",0));
  Ty *exp=mkBin(TY_ARROW,tyUnit(),R);
  /* main scheme vars were created in desugarAll with a var named R; recheck against 1->R here */
  if(g_mainFile) g_filename=g_mainFile;
  checkCore(ms->coreBody,exp);
}

/* ------------------------------------------ acyclicity, affine, reachable */
static void collectConstRefs(Core *e,int **refs,int *n,int *cap){
  if(!e) return;
  if(e->kind==C_CONST) PUSH((*refs),(*n),(*cap),e->symIdx);
  collectConstRefs(e->a,refs,n,cap); collectConstRefs(e->b,refs,n,cap); collectConstRefs(e->c,refs,n,cap);
  collectConstRefs(e->body,refs,n,cap);
}
static int g_dfsState[100000];
static int *g_dfsStack=NULL; static int g_dfsSp=0;
static void dfsCycle(int idx){
  g_dfsState[idx]=1; g_dfsStack[g_dfsSp++]=idx;
  Symbol *s=&g_syms[idx];
  if(s->file) g_filename=s->file;
  if(s->coreBody){
    int *refs=NULL; int n=0,cap=0; collectConstRefs(s->coreBody,&refs,&n,&cap);
    for(int i=0;i<n;i++){
      int r=refs[i]; if(r<0||r>=g_nSyms) continue;
      if(g_dfsState[r]==1){
        StrBuf b; sb_init(&b); sb_adds(&b,"recursive definition cycle: ");
        int in=0; for(int k=0;k<g_dfsSp;k++){ if(g_dfsStack[k]==r) in=1; if(in){ sb_adds(&b,g_syms[g_dfsStack[k]].name); sb_adds(&b," -> "); } }
        sb_adds(&b,g_syms[r].name);
        die_at(g_filename,s->line,s->col,"%s (use the 'fix' combinator for recursion)",b.s);
      }
      if(g_dfsState[r]==0) dfsCycle(r);
    }
  }
  g_dfsStack[--g_dfsSp]=idx; g_dfsState[idx]=2;
}
static void checkAcyclic(void){
  memset(g_dfsState,0,sizeof g_dfsState);
  g_dfsStack=xmalloc(sizeof(int)*(g_nSyms+16));
  for(int i=0;i<g_nSyms;i++) if(g_dfsState[i]==0) dfsCycle(i);
}
static int binderInLam(Core *e,int bid){ for(int i=0;i<e->nb;i++) if(e->binderIds[i]==bid) return 1; return 0; }
static int usageOf(Core *e,int bid){
  if(!e) return 0;
  switch(e->kind){
   case C_VAR: return e->binderId==bid?1:0;
   case C_LAM: return binderInLam(e,bid)?0:usageOf(e->body,bid);
   case C_APP: case C_PAIR: case C_PATHAPP: case C_COMP: case C_IAND: case C_IOR: return usageOf(e->a,bid)+usageOf(e->b,bid);
   case C_PATHLAM: return usageOf(e->body,bid);
   case C_REFL: case C_INEG: return e->a?usageOf(e->a,bid):0;
   case C_CASE: { int u=usageOf(e->c,bid); int x=usageOf(e->a,bid), y=usageOf(e->b,bid); return u+(x>y?x:y); }
   default: return 0;
  }
}
static int symUseOf(Core *e,int sym){
  if(!e) return 0;
  switch(e->kind){
   case C_CONST: return e->symIdx==sym?1:0;
   case C_LAM: return symUseOf(e->body,sym);
   case C_APP: case C_PAIR: case C_PATHAPP: case C_COMP: case C_IAND: case C_IOR: return symUseOf(e->a,sym)+symUseOf(e->b,sym);
   case C_PATHLAM: return symUseOf(e->body,sym);
   case C_REFL: case C_INEG: return e->a?symUseOf(e->a,sym):0;
   case C_CASE: { int u=symUseOf(e->c,sym); int x=symUseOf(e->a,sym), y=symUseOf(e->b,sym); return u+(x>y?x:y); }
   default: return 0;
  }
}
static void checkAffineCore(Core *e){
  if(!e) return;
  if(e->kind==C_LAM){
    for(int i=0;i<e->nb;i++){
      BinderInfo *bi=&g_binders[e->binderIds[i]];
      Ty *bt=bi->isNat?tyNatSort():(bi->isTag?tyTagSort():(bi->type?resolveTy(bi->type):NULL));
      if(bt&&!shareableTy(bt)){
        int u=usageOf(e->body,e->binderIds[i]);
        /* Desugared %ctx binders may be duplicated by the pairing diagonal
           when threading pure parts of a context; user-named binders and
           direct channel binders are strictly affine (used at most once:
           weakening allowed, contraction disallowed). */
        int isUserBinder = bi->name && bi->name[0]!='%';
        int isChan = bt->kind==TY_INLET||bt->kind==TY_OUTLET;
        if((isUserBinder||isChan)&&u>1)
          DIE(e->line,e->col,"affine variable '%s' of type %s used %d times (affine values may be used at most once; thread them instead)",bi->name,tyToString(bt),u);
      }
    }
  }
  checkAffineCore(e->a); checkAffineCore(e->b); checkAffineCore(e->c); checkAffineCore(e->body);
}
static void checkAffine(void){
  for(int i=0;i<g_nSyms;i++){ Symbol *s=&g_syms[i]; if(s->file) g_filename=s->file; if(s->coreBody) checkAffineCore(s->coreBody); }
  /* affine-valued global constants may be referenced at most once overall */
  for(int i=0;i<g_nSyms;i++){
    Symbol *s=&g_syms[i];
    if(s->file) g_filename=s->file;
    Ty *t=resolveTy(s->scheme);
    if(!t) continue;
    if(t->kind==TY_ARROW||t->kind==TY_PI) continue;
    if(shareableTy(t)) continue;
    int total=0;
    for(int j=0;j<g_nSyms;j++) if(g_syms[j].coreBody) total+=symUseOf(g_syms[j].coreBody,i);
    if(total>1) die_at(g_filename,s->line,s->col,"affine global '%s' referenced %d times (it is one channel value; thread it instead)",s->name,total);
  }
}
static void markReachable(int idx){
  if(idx<0||idx>=g_nSyms||g_syms[idx].reachable) return;
  g_syms[idx].reachable=1;
  Symbol *s=&g_syms[idx];
  if(!s->coreBody) return;
  int *refs=NULL; int n=0,cap=0; collectConstRefs(s->coreBody,&refs,&n,&cap);
  for(int i=0;i<n;i++) markReachable(refs[i]);
}
static void checkReachable(void){
  Symbol *ms=symFind("__main");
  if(ms) markReachable(symIndex(ms));
  for(int i=0;i<g_nSyms;i++){
    Symbol *s=&g_syms[i]; if(!s->reachable) continue;
    if(s->coreBody) continue;
    die_at(s->file?s->file:g_filename,s->line,s->col,"no implementation for '%s' on architecture %s (declared in a theory but no impl layer for this architecture gives it a body; combinators live in libraries, not in the compiler)",s->name,g_arch);
  }
  for(int i=0;i<g_nSyms;i++){
    Symbol *s=&g_syms[i];
    if(!s->coreBody&&!s->reachable&&s->hasDecl&&strcmp(s->name,"__main")!=0)
      warn_at(s->file?s->file:g_filename,s->line,s->col,"'%s' is declared but never implemented/used on %s",s->name,g_arch);
  }
}

/* --------------------------------------------------------------- codegen */
static StrBuf g_codeBuf, g_bodiesBuf, g_primBuf, *g_cur=NULL;
static Core **g_lamQueue=NULL; static int g_lamQHead=0,g_lamQN=0,g_lamQCap=0;
static int g_labelCounter=1;
static char **g_cellLabels=NULL;

static unsigned long long g_uuidCounter=1;
static char *expandUuid(const char *text){
  StrBuf b; sb_init(&b);
  unsigned long long id=g_uuidCounter++;
  size_t len=strlen(text);
  for(size_t i=0;i<len;){
    if(i+5<=len&&strncmp(text+i,"%uuid",5)==0){ sb_addf(&b,"%llu",id); i+=5; }
    else { sb_addn(&b,text+i,1); i++; }
  }
  return b.s;
}
static const char *cellLabel(int idx){
  if(!g_cellLabels){ g_cellLabels=xmalloc(sizeof(char*)*g_nSyms); for(int i=0;i<g_nSyms;i++){ char *m=xstrdup(g_syms[i].name); for(char *q=m;*q;q++) if(!isalnum((unsigned char)*q)&&*q!='_') *q='_'; char buf[1024]; snprintf(buf,sizeof buf,"__yuta_def_%d_%s",i,m); g_cellLabels[i]=xstrdup(buf); } }
  return g_cellLabels[idx];
}
static void emit(const char *fmt,...){ char tmp[4096]; va_list ap; va_start(ap,fmt); vsnprintf(tmp,sizeof tmp,fmt,ap); va_end(ap); sb_adds(g_cur,tmp); }
static unsigned long long maskFor(long long n){ if(n<=0) return 0; if(n>=64) return ~0ULL; return (1ULL<<n)-1ULL; }
static void ensureAsm(Core *e){
  if(e->asmEmitted) return;
  e->asmEmitted=1;
  int id=g_labelCounter++;
  snprintf(e->asmCodeLabel,sizeof e->asmCodeLabel,"Lyuta_asm_%d",id);
  snprintf(e->asmDataLabel,sizeof e->asmDataLabel,"Lyuta_asmcl_%d",id);
  char *ex=expandUuid(e->asmText?e->asmText:"");
  sb_addf(&g_primBuf,"%s:\n%s\n ret\n",e->asmCodeLabel,ex);
}

/* Frame slots are LOGICAL word indices (arch-neutral): slot 0 is the
 * saved frame pointer and slot 1 the env pointer (both maintained by the
 * __yuta_enter/__yuta_leave ABI routines); compiler locals start at 2. */
typedef struct { int binderId; int slot; } SlotEnt;
static int slotOffset(SlotEnt *slots,int n,int bid,Core *node){
  for(int i=0;i<n;i++) if(slots[i].binderId==bid) return slots[i].slot;
  DIE(node?node->line:1,node?node->col:1,"internal error: unbound variable in code generation");
  return 0;
}
static void collectFreeRec(Core *e,int *bound,int nBound,int **capList,int *nCap,int *capCap){
  if(!e) return;
  if(e->kind==C_VAR){
    for(int i=0;i<nBound;i++) if(bound[i]==e->binderId) return;
    for(int i=0;i<*nCap;i++) if((*capList)[i]==e->binderId) return;
    PUSH((*capList),(*nCap),(*capCap),e->binderId);
    return;
  }
  if(e->kind==C_LAM){
    int saved=nBound;
    for(int i=0;i<e->nb;i++){ /* bound array may need growth: caller provides big buffer */ bound[nBound++]=e->binderIds[i]; }
    collectFreeRec(e->body,bound,nBound,capList,nCap,capCap);
    nBound=saved; (void)nBound;
    return;
  }
  collectFreeRec(e->a,bound,nBound,capList,nCap,capCap);
  collectFreeRec(e->b,bound,nBound,capList,nCap,capCap);
  collectFreeRec(e->c,bound,nBound,capList,nCap,capCap);
  collectFreeRec(e->body,bound,nBound,capList,nCap,capCap);
}
static void computeCaptures(Core *e){
  if(e->capturesDone) return;
  e->capturesDone=1;
  int *bound=xmalloc(sizeof(int)*4096); int nb=0;
  for(int i=0;i<e->nb&&nb<4096;i++) bound[nb++]=e->binderIds[i];
  int *caps=NULL; int n=0,cap=0;
  collectFreeRec(e->body,bound,nb,&caps,&n,&cap);
  e->captures=caps; e->ncap=n;
}
static void compileCore(Core *e,SlotEnt *slots,int nslots);
static void compileLamBodyInto(Core *e){
  StrBuf *saved=g_cur; g_cur=&g_bodiesBuf;
  computeCaptures(e);
  if(!e->codeLabel[0]) snprintf(e->codeLabel,sizeof e->codeLabel,"Lyuta_lam_%d",g_labelCounter++);
  /* logical slots: 0=saved frame, 1=env, 2..2+ncap-1 captures,
   * 2+ncap argument, then one slot per pattern binder */
  int argSlot=2+e->ncap;
  int total=argSlot+1+e->nb;
  emit("%s:\n call __yuta_enter\n.dw %d\n",e->codeLabel,total);
  emit(" call __yuta_storeslot\n.dw %d\n",argSlot); /* acc = argument on entry */
  SlotEnt *ns=xmalloc(sizeof(SlotEnt)*(total?total:1)); int nn=0;
  for(int i=0;i<e->ncap;i++){
    emit(" call __yuta_loadslot\n.dw 1\n");      /* acc = env */
    emit(" call __yuta_wordidx\n.dw %d\n",i);    /* acc = env[i] = capture i */
    emit(" call __yuta_storeslot\n.dw %d\n",2+i);
    ns[nn].binderId=e->captures[i]; ns[nn].slot=2+i; nn++;
  }
  for(int j=0;j<e->nb;j++){
    int slot=argSlot+1+j;
    emit(" call __yuta_loadslot\n.dw %d\n",argSlot);
    for(int s2=0;s2<e->patStepsLen[j];s2++) emit(" call __yuta_wordidx\n.dw %d\n",e->patSteps[j][s2]);
    emit(" call __yuta_storeslot\n.dw %d\n",slot);
    ns[nn].binderId=e->binderIds[j]; ns[nn].slot=slot; nn++;
  }
  compileCore(e->body,ns,nn);
  emit(" call __yuta_leave\n.dw %d\n ret\n",total);
  g_cur=saved;
}
static void compileLamCreation(Core *e,SlotEnt *slots,int nslots){
  computeCaptures(e);
  if(!e->codeLabel[0]) snprintf(e->codeLabel,sizeof e->codeLabel,"Lyuta_lam_%d",g_labelCounter++);
  if(!e->queued){ e->queued=1; PUSH(g_lamQueue,g_lamQN,g_lamQCap,e); }
  if(e->ncap>0){
    for(int i=0;i<e->ncap;i++){
      emit(" call __yuta_loadslot\n.dw %d\n",slotOffset(slots,nslots,e->captures[i],e));
      emit(" call __yuta_push\n");
    }
    emit(" call __yuta_mkblock\n.dw %d\n",e->ncap); /* acc = env block */
  } else {
    emit(" call __yuta_imm\n.dw 0\n"); /* no captures: env = 0 */
  }
  emit(" call __yuta_mklam\n.dw %s\n",e->codeLabel); /* acc = closure [code][env] */
}
static void emitBitsConstEval(long long nbits,unsigned long long word,Core *node){
  if(nbits<0||nbits>64) DIE(node->line,node->col,"bits size %lld out of range (0..64)",nbits);
  word&=maskFor(nbits);
  emit(" call __yuta_imm\n.dw %llu\n",word);
}
/* After evaluating a core node whose (checked) type is bits[n] with a
 * concrete n, mask the register value to n bits.  bits values are plain
 * machine integers (like u8/u16/u32/u64 in registers); the invariant is
 * that they are always kept masked.  Symbolic sizes (inside generic
 * definitions) cannot be masked statically and are left to the
 * producers, which mask at concrete instantiations. */
static void compileCore(Core *e,SlotEnt *slots,int nslots);
static void compileCoreRaw(Core *e,SlotEnt *slots,int nslots);
static void emitMaskBits(Core *e){
  if(!e->type) return;
  Ty *t=resolveTy(e->type);
  if(!t||t->kind!=TY_BITS) return;
  Aff a=affineOf(t->nat);
  if(a.n!=0) return; /* symbolic size */
  long long n=a.konst;
  if(n<0) n=0;
  emit(" call __yuta_mask\n.dw %lld\n",n); /* routine masks acc to n bits (noop if n >= word bits) */
}
static void compileCore(Core *e,SlotEnt *slots,int nslots){
  compileCoreRaw(e,slots,nslots);
  if(e->kind!=C_BITSCONST) emitMaskBits(e);
}
static Core *pathConstructor(Core *p,int depth){
  if(!p||depth>64) return NULL;
  if(p->kind==C_APP||p->kind==C_COMP||p->kind==C_PATHAPP){
    Core *n=normaliseCore(p);
    if(n&&n!=p){
      if(n->kind!=p->kind) return pathConstructor(n,depth+1);
      p=n;
    }
  }
  if(p->kind==C_REFL||p->kind==C_PATHLAM) return p;
  if(p->kind==C_CONST&&p->symIdx>=0&&p->symIdx<g_nSyms){
    Core *body=g_syms[p->symIdx].coreBody;
    if(body) return pathConstructor(body,depth+1);
  }
  return NULL;
}
static int coreOccursBinder(Core *e,int bid){
  if(!e) return 0;
  if(e->kind==C_VAR) return e->binderId==bid;
  if(e->kind==C_LAM){
    for(int i=0;i<e->nb;i++) if(e->binderIds[i]==bid) return 0;
  }
  return coreOccursBinder(e->a,bid)||coreOccursBinder(e->b,bid)||coreOccursBinder(e->c,bid)||coreOccursBinder(e->body,bid);
}
static int pathIsRefl(Core *p){
  Core *c=pathConstructor(p,0); if(!c) return 0;
  Ty *pt=c->type?resolveTy(c->type):NULL;
  if(!pt&&p->type) pt=resolveTy(p->type);
  if(!pt&&p->kind==C_CONST&&p->symIdx>=0&&p->symIdx<g_nSyms) pt=resolveTy(g_syms[p->symIdx].scheme);
  if(!isUniversePath(pt)||!pt->typeA||!pt->typeB) return 0;
  if(c->kind==C_REFL) return typesDefEq(pt->typeA,pt->typeB);
  if(c->kind!=C_PATHLAM) return 0;
  Core *fun=c->body;
  if(!fun||fun->kind!=C_LAM||fun->nb!=1) return 0;
  int bid=fun->binderIds[0];
  if(coreOccursBinder(fun->body,bid)) return 0;
  Core *v=normaliseCore(fun->body);
  if(!v||v->kind!=C_TYPE) return 0;
  return typesDefEq(v->typeValue,pt->typeA)&&typesDefEq(v->typeValue,pt->typeB);
}
static int isPathSym(Core *p,Core **innerOut){
  if(!p||p->kind!=C_APP||!coreConstIs(p->a,"sym")) return 0;
  if(innerOut) *innerOut=p->b;
  return 1;
}
static int isPathComp(Core *p,Core **pOut,Core **qOut){
  if(!p||p->kind!=C_APP||!p->a||p->a->kind!=C_APP||!coreConstIs(p->a->a,"compPath")) return 0;
  if(pOut) *pOut=p->a->b;
  if(qOut) *qOut=p->b;
  return 1;
}
static int isPathCong(Core *p,Core **fOut,Core **qOut){
  if(!p||p->kind!=C_APP||!p->a||p->a->kind!=C_APP||!coreConstIs(p->a->a,"cong")) return 0;
  if(fOut) *fOut=p->a->b;
  if(qOut) *qOut=p->b;
  return 1;
}
static Core *reducePathApplication(Core *e){
  Core *symInner=NULL, *p1=NULL, *p2=NULL, *cf=NULL, *cp=NULL;
  if(isPathSym(e->a,&symInner)){
    Core *neg=mkCore(C_INEG,e->b->line,e->b->col); neg->a=e->b;
    Core *app=coreBinary(C_PATHAPP,symInner,neg,e);
    return reducePathApplication(app);
  }
  if(isPathComp(e->a,&p1,&p2)){
    Core *ni=normaliseCore(e->b);
    if(ni&&ni->kind==C_I0) return reducePathApplication(coreBinary(C_PATHAPP,p1,ni,e));
    if(ni&&ni->kind==C_I1) return reducePathApplication(coreBinary(C_PATHAPP,p2,ni,e));
  }
  if(isPathCong(e->a,&cf,&cp)){
    Core *pi=reducePathApplication(coreBinary(C_PATHAPP,cp,e->b,e));
    if(pi) return normaliseCore(coreBinary(C_APP,cf,pi,e));
  }
  Core *p=pathConstructor(e->a,0);
  if(p&&p->kind==C_REFL){
    if(p->a) return p->a;
    Ty *pt=p->type?resolveTy(p->type):NULL;
    if(pt&&pt->kind==TY_PATH&&pt->typeA&&pt->typeB){
      Core *i=normaliseCore(e->b);
      return makeTypeValue(i&&i->kind==C_I1?pt->typeB:pt->typeA,e->line,e->col);
    }
  }
  if(p&&p->kind==C_PATHLAM) return normaliseCore(coreBinary(C_APP,p->body,e->b,e));
  if(!coreHasPathType(e->a)) return coreBinary(C_APP,e->a,e->b,e);
  return NULL;
}
static void reduceCubicalCore(Core **slot){
  Core *e=*slot; if(!e) return;
  if(e->kind==C_APP&&isCccTransport(e->a)){
    Core *symInner=NULL, *p1=NULL, *p2=NULL;
    if(pathIsRefl(e->b)||(isPathSym(e->b,&symInner)&&pathIsRefl(symInner))){
      Symbol *id=symFind("id");
      if(id){
        Core *r=mkCore(C_CONST,e->line,e->col); r->symIdx=symIndex(id); r->symName=xstrdup(id->name); r->type=e->type;
        *slot=r; return;
      }
    }
    if(isPathComp(e->b,&p1,&p2)){
      Core *t1=coreBinary(C_APP,cloneCore(e->a),p1,e);
      Core *t2=coreBinary(C_APP,cloneCore(e->a),p2,e);
      Core *comp=coreBinary(C_COMP,t2,t1,e);
      comp->type=e->type;
      *slot=comp;
      reduceCubicalCore(slot);
      return;
    }
  }
  if(e->kind==C_PATHAPP){
    Core *reduced=reducePathApplication(e);
    if(reduced){ *slot=reduced; reduceCubicalCore(slot); return; }
  }
  if(e->kind==C_APP&&e->b&&(e->b->kind==C_I0||e->b->kind==C_I1)){
    Core *f=e->a;
    if(f->kind==C_CONST&&f->symIdx>=0&&f->symIdx<g_nSyms&&g_syms[f->symIdx].coreBody)
      f=g_syms[f->symIdx].coreBody;
    if(f->kind==C_LAM&&f->nb==1&&!coreOccursBinder(f->body,f->binderIds[0])){
      *slot=cloneCore(f->body); reduceCubicalCore(slot); return;
    }
    if(f->kind==C_LAM&&f->nb==1&&f->body->kind==C_APP&&f->body->b&&f->body->b->kind==C_APP&&
       coreConstIs(f->body->b->a,"unit")&&f->body->b->b&&f->body->b->b->kind==C_VAR&&
       f->body->b->b->binderId==f->binderIds[0]&&!coreOccursBinder(f->body->a,f->binderIds[0])){
      Core *u=mkCore(C_UNIT,e->b->line,e->b->col); u->type=tyUnit();
      *slot=coreBinary(C_APP,cloneCore(f->body->a),u,e); reduceCubicalCore(slot); return;
    }
  }
  reduceCubicalCore(&e->a); reduceCubicalCore(&e->b); reduceCubicalCore(&e->c); reduceCubicalCore(&e->body);
}
static void reduceCubical(void){
  for(int i=0;i<g_nSyms;i++) if(g_syms[i].coreBody){
    if(g_syms[i].file) g_filename=g_syms[i].file;
    reduceCubicalCore(&g_syms[i].coreBody);
  }
}
static void compileCoreRaw(Core *e,SlotEnt *slots,int nslots){
  switch(e->kind){
   case C_VAR: emit(" call __yuta_loadslot\n.dw %d\n",slotOffset(slots,nslots,e->binderId,e)); return;
   case C_BITSCONST: emitBitsConstEval(e->bitsN,e->bitsW,e); return;
   case C_UNIT: emit(" call __yuta_imm\n.dw __yuta_unit\n"); return;
   case C_I0: case C_I1: case C_INEG: case C_IAND: case C_IOR:
     DIE(e->line,e->col,"cannot emit a compile-only interval value at runtime; use it only in path application or type-level expressions");
     return;
   case C_PATHAPP: {
     Core *reduced=reducePathApplication(e);
     if(reduced){ compileCore(reduced,slots,nslots); return; }
     DIE(e->line,e->col,"cannot eliminate an opaque path at runtime; use a computable path constructor");
     return; }
   case C_PATHLAM: case C_COMP: case C_REFL: case C_TYPE:
     DIE(e->line,e->col,"cannot emit an opaque cubical value at runtime; reduce or erase it before code generation");
     return;
   case C_ASM: ensureAsm(e); emit(" call __yuta_imm\n.dw %s\n",e->asmDataLabel); return;
   case C_LAM: compileLamCreation(e,slots,nslots); return;
   case C_CONST:
     emit(" call __yuta_imm\n.dw %s\n",cellLabel(e->symIdx));
     emit(" call __yuta_wordidx\n.dw 0\n"); /* acc = [cell] */
     return;
   case C_APP:
     if(isCccTransport(e->a))
       DIE(e->line,e->col,"transport along a non-reflexive path is not computable; use refl or a structural path");
     compileCore(e->a,slots,nslots);
     emit(" call __yuta_push\n");
     compileCore(e->b,slots,nslots);
     emit(" call __yuta_callind\n");
     return;
   case C_PAIR:
     compileCore(e->a,slots,nslots);
     emit(" call __yuta_push\n");
     compileCore(e->b,slots,nslots);
     emit(" call __yuta_pair\n");
     return;
   case C_CASE:
     compileCore(e->a,slots,nslots); emit(" call __yuta_push\n");
     compileCore(e->b,slots,nslots); emit(" call __yuta_push\n");
     compileCore(e->c,slots,nslots);
     emit(" call __yuta_case\n");
     return;
  }
}
/* topological order of reachable defs (dependencies first) */
static int *g_topo=NULL; static int g_topoN=0,g_topoCap=0; static int *g_topoSeen=NULL;
static void topoVisit(int idx){
  if(idx<0||idx>=g_nSyms||g_topoSeen[idx]) return;
  g_topoSeen[idx]=1;
  Symbol *s=&g_syms[idx]; if(!s->coreBody) return;
  int *refs=NULL; int n=0,cap=0; collectConstRefs(s->coreBody,&refs,&n,&cap);
  for(int i=0;i<n;i++) topoVisit(refs[i]);
  PUSH(g_topo,g_topoN,g_topoCap,idx);
}
static AsmBlockLayer *findBlock(AsmBlockLayer *arr,int n,const char *arch,const char *what,int *line){
  AsmBlockLayer *found=NULL;
  for(int i=0;i<n;i++) if(strcmp(arr[i].arch,arch)==0){
    if(found) die_at(g_filename,arr[i].line,1,"duplicate %s for architecture %s",what,arch);
    found=&arr[i]; if(line) *line=arr[i].line;
  }
  return found;
}
static int isCompileOnlyTy(Ty *t){
  t=resolveTy(t);
  if(!t) return 0;
  return t->kind==TY_INTERVAL||t->kind==TY_UNIVERSE||t->kind==TY_PATH;
}
static char *generateAsm(void){
  sb_init(&g_codeBuf); sb_init(&g_bodiesBuf); sb_init(&g_primBuf);
  g_cur=&g_codeBuf;
  int mainIdx=symIndex(symFind("__main"));
  g_topoSeen=xmalloc(sizeof(int)*g_nSyms); memset(g_topoSeen,0,sizeof(int)*g_nSyms);
  topoVisit(mainIdx);
  emit("_start:\n");
  for(int i=0;i<g_topoN;i++){
    int idx=g_topo[i]; Symbol *s=&g_syms[idx];
    if(s->file) g_filename=s->file;
    compileCore(s->coreBody,NULL,0);
    emit(" call __yuta_storecell\n.dw %s\n",cellLabel(idx));
  }
  for(int i=0;i<g_topoN;i++){
    int idx=g_topo[i]; Symbol *s=&g_syms[idx];
    if(isCompileOnlyTy(s->scheme)){
      if(s->file) g_filename=s->file;
      DIE(s->line,s->col,"compile-only symbol '%s' of type %s survived erasure into codegen",s->name,tyToString(s->scheme));
    }
  }
  /* apply main to unit, then exit via the backend routine */
  emit(" call __yuta_imm\n.dw %s\n call __yuta_wordidx\n.dw 0\n call __yuta_push\n call __yuta_imm\n.dw __yuta_unit\n call __yuta_callind\n call __yuta_exit\n",cellLabel(mainIdx));
  while(g_lamQHead<g_lamQN){ Core *e=g_lamQueue[g_lamQHead++]; compileLamBodyInto(e); }
  StrBuf out; sb_init(&out);
  AsmBlockLayer *hdr=findBlock(g_headers,g_nHeaders,g_arch,"header",NULL);
  if(hdr){ char *ex=expandUuid(hdr->text); sb_adds(&out,ex); sb_adds(&out,"\n"); }
  sb_adds(&out,".section text\n");
  sb_adds(&out,g_codeBuf.s);
  sb_adds(&out,g_bodiesBuf.s);
  sb_adds(&out,g_primBuf.s);
  sb_adds(&out,".section data\n");
  for(int i=0;i<g_nSyms;i++) if(g_topoSeen[i]) sb_addf(&out,"%s: .cell\n",cellLabel(i));
  /* asm closures: walk all cores */
  /* (collected by traversing every core body) */
  {
    /* simple recursive walk via stack */
    Core **stack=NULL; int sn=0,sc=0;
    for(int i=0;i<g_nSyms;i++) if(g_syms[i].coreBody) PUSH(stack,sn,sc,g_syms[i].coreBody);
    while(sn>0){
      Core *e=stack[--sn];
      if(e->kind==C_ASM&&e->asmEmitted) sb_addf(&out,"%s: .dw %s\n.dw 0\n",e->asmDataLabel,e->asmCodeLabel);
      if(e->a) PUSH(stack,sn,sc,e->a);
      if(e->b) PUSH(stack,sn,sc,e->b);
      if(e->c) PUSH(stack,sn,sc,e->c);
      if(e->body) PUSH(stack,sn,sc,e->body);
    }
  }
  sb_adds(&out,".section text\n");
  AsmBlockLayer *ftr=findBlock(g_footers,g_nFooters,g_arch,"footer",NULL);
  if(ftr){ char *ex=expandUuid(ftr->text); sb_adds(&out,ex); sb_adds(&out,"\n"); }
  return out.s;
}

/* ------------------------------------------------------------------- main */
static void usage(FILE *f){
  fprintf(f,"usage: yuta [--arch NAME] -o OUT.asm  LIB.yu... FILE.yu   (or: yuta ... FILE.yu > out.asm)\n");
  fprintf(f,"  yuta [options] FILE.yu...   (library files first; all layers are pooled into one program)\n");
  fprintf(f,"  --arch NAME   backend name: selects impl/header/footer layers (default x86_64).  The compiler\n");
  fprintf(f,"                itself knows no architecture and only prints assembly text; assembling is done\n");
  fprintf(f,"                by the matching assembler tool (gasm for x86_64, smasm for sm83, cc/as, rgbasm...)\n");
  fprintf(f,"  -o OUT        assembly output file; default stdout\n");
}
static char *readFile(const char *path,size_t *lenOut){
  FILE *f=fopen(path,"rb"); if(!f){ fprintf(stderr,"yuta: cannot open '%s'\n",path); exit(1); }
  fseek(f,0,SEEK_END); long sz=ftell(f); fseek(f,0,SEEK_SET);
  if(sz<0) sz=0;
  char *buf=xmalloc((size_t)sz+1); size_t rd=fread(buf,1,(size_t)sz,f); fclose(f);
  buf[rd]=0; if(lenOut) *lenOut=rd; return buf;
}
static void writeFile(const char *path,const char *data){
  FILE *f=fopen(path,"wb"); if(!f){ fprintf(stderr,"yuta: cannot write '%s'\n",path); exit(1); }
  fputs(data,f); fclose(f);
}
int main(int argc,char **argv){
  const char *inputs[256]; int nInputs=0; const char *output=NULL;
  for(int i=1;i<argc;i++){
    if(strcmp(argv[i],"-o")==0){ if(++i>=argc){ usage(stderr); return 2; } output=argv[i]; }
    else if(strcmp(argv[i],"--arch")==0){ if(++i>=argc){ usage(stderr); return 2; } g_arch=argv[i]; }
    else if(strcmp(argv[i],"--help")==0||strcmp(argv[i],"-h")==0){ usage(stdout); return 0; }
    else if(argv[i][0]=='-'&&argv[i][1]){ fprintf(stderr,"yuta: unknown option '%s'\n",argv[i]); usage(stderr); return 2; }
    else if(nInputs<256) inputs[nInputs++]=argv[i];
    else { fprintf(stderr,"yuta: too many input files\n"); return 2; }
  }
  if(!nInputs){ usage(stderr); return 2; }

  for(int fi=0;fi<nInputs;fi++){
    size_t len=0; char *src=readFile(inputs[fi],&len); g_filename=inputs[fi];
    scInit(src,len,inputs[fi]);
    parseProgram();
  }

  checkAliasDups();
  checkTheoryImports();
  addTheoryDefs();
  selectElabs();
  addImplDefs();
  resolveAllTypeIndices();

  for(int i=0;i<g_nSyms;i++){ Symbol *s=&g_syms[i]; if(s->surfBody) s->surfBody=expandExpr(s->surfBody); }
  if(g_mainExpr){ if(g_mainFile) g_filename=g_mainFile; g_mainExpr=expandExpr(g_mainExpr); }
  if(!g_mainExpr) die_at(g_mainFile?g_mainFile:g_filename,g_mainLine,g_mainCol,"missing 'main is ...' layer");

  if(getenv("YUTA_DEBUG")) fprintf(stderr,"[surface-check]\n");
  surfaceCheckAll();
  if(getenv("YUTA_DEBUG")) fprintf(stderr,"[desugar]\n");
  desugarAll();
  if(getenv("YUTA_DEBUG")) fprintf(stderr,"[typecheck]\n");
  typecheckAll();
  if(getenv("YUTA_DEBUG")) fprintf(stderr,"[acyclic]\n");
  checkAcyclic();
  if(getenv("YUTA_DEBUG")) fprintf(stderr,"[affine]\n");
  checkAffine();
  reduceCubical();
  checkReachable();

  if(getenv("YUTA_DEBUG")) fprintf(stderr,"[codegen]\n");
  char *asmText=generateAsm();
  if(output) writeFile(output,asmText);
  else fputs(asmText,stdout);
  return 0;
}
