/* smasm -- minimal SM83 (Game Boy CPU) assembler, standalone tool.
 *
 * This is NOT part of the yuta compiler: it is the GB equivalent of
 * `cc` for the x86 backend.  yuta prints assembly text (labels, calls,
 * .dw/.cell data, .section text|data) plus raw SM83 asm blocks and
 * header/footer text from the backend library; smasm assembles that
 * text (SM83 dialect below) into a .gb ROM image.  smasm knows only
 * assembler syntax and the ROM layout -- no compiler semantics.
 *
 * Dialect:
 *   - labels:  name:            (case sensitive)
 *   - comments: ; to end of line
 *   - registers: a b c d e h l, pairs bc de hl sp af; memory (hl),
 *     (hl+), (hl-), (bc), (de), (nn) absolute, ldh (n),a / ldh a,(n)
 *   - immediates: decimal, 0x.., $.., labels, label+num, label-num
 *   - directives: .org n, .section rom|wram, .db v,..., .dw v,...,
 *     .ds n, .checksum (GB header checksum byte), .globalchecksum
 *     (2-byte global checksum, big-endian)
 *   - instructions: the SM83 subset emitted by yuta's sm83 backend
 *     and used by the sm83 library files (ld/inc/dec/add/sub/and/xor/or/cp,
 *     add hl,rr, add sp,e8, ld hl,sp+e8, jp/jr/call/ret (+cond),
 *     push/pop, ldh, CB sla/srl/rl/rr, nop/halt/di/ei/cpl/scf/ccf).
 *
 * ROM output: the rom section placed at its .org addresses, zero
 * padded up to a power-of-two size of at least 32 KiB.  Checksums are
 * patched when the corresponding directives were used.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <stdarg.h>
#include <stdint.h>

static void die(const char *msg, int line){
  fprintf(stderr, "smasm: line %d: %s\n", line, msg);
  exit(1);
}
static void *xrealloc(void *p, size_t n){ void *q = realloc(p, n ? n : 1); if(!q){ fprintf(stderr,"smasm: out of memory\n"); exit(1);} return q; }
static void *xmalloc(size_t n){ void *q = malloc(n ? n : 1); if(!q){ fprintf(stderr,"smasm: out of memory\n"); exit(1);} return q; }
static char *xstrdup(const char *s){ size_t n = strlen(s); char *p = xmalloc(n + 1); memcpy(p, s, n + 1); return p; }

/* ---------------- labels ---------------- */
typedef struct { char *name; long addr; } Label;
static Label *g_labels = NULL; static int g_nLabels = 0, g_capLabels = 0;
static Label *findLabel(const char *name){
  for(int i = 0; i < g_nLabels; i++) if(strcmp(g_labels[i].name, name) == 0) return &g_labels[i];
  return NULL;
}
static void defLabel(const char *name, long addr, int line){
  if(findLabel(name)){ fprintf(stderr, "smasm: line %d: duplicate label '%s'\n", line, name); exit(1); }
  if(g_nLabels >= g_capLabels){ g_capLabels = g_capLabels ? g_capLabels * 2 : 256; g_labels = xrealloc(g_labels, sizeof(Label) * g_capLabels); }
  g_labels[g_nLabels].name = xstrdup(name);
  g_labels[g_nLabels].addr = addr;
  g_nLabels++;
}

/* ---------------- rom image ---------------- */
static uint8_t *g_rom = NULL; static size_t g_romCap = 0; static long g_romHigh = 0;
static long g_hdrChkPos = -1, g_globChkPos = -1; /* rom addresses */
static void romEnsure(long addr){
  if(addr < 0) return;
  if((size_t)addr >= g_romCap){
    size_t nc = g_romCap ? g_romCap : 0x8000;
    while((size_t)addr >= nc) nc *= 2;
    g_rom = xrealloc(g_rom, nc);
    memset(g_rom + g_romCap, 0, nc - g_romCap);
    g_romCap = nc;
  }
}
static void romPut(long addr, int byte){
  romEnsure(addr);
  g_rom[addr] = (uint8_t)byte;
  if(addr + 1 > g_romHigh) g_romHigh = addr + 1;
}

/* ---------------- assembler state ---------------- */
enum { SEC_ROM = 0, SEC_WRAM = 1 };
static int g_section = SEC_ROM;
static long g_orgRom = 0, g_orgWram = 0xC000;
static long curOrg(void){ return g_section == SEC_ROM ? g_orgRom : g_orgWram; }
static void setOrg(long v){ if(g_section == SEC_ROM) g_orgRom = v; else g_orgWram = v; }

/* ---------------- lexing helpers ---------------- */
static void trim(char *s){
  /* trim trailing whitespace/newline in place (leading handled by caller skipping) */
  size_t n = strlen(s);
  while(n > 0 && (s[n-1] == ' ' || s[n-1] == '\t' || s[n-1] == '\r' || s[n-1] == '\n')) s[--n] = 0;
}
static char *lskip(char *s){ while(*s == ' ' || *s == '\t') s++; return s; }
static int isIdentStart(int c){ return isalpha((unsigned char)c) || c == '_' || c == '.'; }
static int isIdentChar(int c){ return isalnum((unsigned char)c) || c == '_' || c == '.'; }

/* parse a plain number at *p (decimal / 0x / $hex / negative). Returns chars consumed or 0. */
static int parseNumber(const char *s, long *out){
  const char *p = s; int neg = 0;
  if(*p == '-'){ neg = 1; p++; } else if(*p == '+') p++;
  unsigned long long v = 0; int any = 0;
  if(p[0] == '0' && (p[1] == 'x' || p[1] == 'X')){
    p += 2;
    while(isxdigit((unsigned char)*p)){ v = v * 16 + (isdigit((unsigned char)*p) ? *p - '0' : (tolower((unsigned char)*p) - 'a' + 10)); p++; any = 1; }
  } else if(*p == '$'){
    p++;
    while(isxdigit((unsigned char)*p)){ v = v * 16 + (isdigit((unsigned char)*p) ? *p - '0' : (tolower((unsigned char)*p) - 'a' + 10)); p++; any = 1; }
  } else {
    while(isdigit((unsigned char)*p)){ v = v * 10 + (*p - '0'); p++; any = 1; }
  }
  if(!any) return 0;
  *out = neg ? -(long)v : (long)v;
  return (int)(p - s);
}

/* operand kinds */
enum { OP_REG8, OP_MEMHL, OP_MEMHLINC, OP_MEMHLDEC, OP_MEMBC, OP_MEMDE,
       OP_PAIR, OP_AF, OP_IMM, OP_MEMIMM, OP_COND, OP_SPOFF, OP_MEMC, OP_INVALID };
typedef struct {
  int kind;
  int reg;        /* reg8 code 0..7 (b,c,d,e,h,l,(hl),a) or pair code */
  long imm;       /* immediate value (pass2 resolved) */
  int isLabel;    /* imm came from a label (for errors) */
  long spoff;     /* signed offset for OP_SPOFF */
} Op;

static void lowerCopy(char *dst, const char *src, size_t cap){
  size_t i = 0;
  for(; src[i] && i + 1 < cap; i++) dst[i] = (char)tolower((unsigned char)src[i]);
  dst[i] = 0;
}
/* trim operand string in place, return start */
static char *opTrim(char *s){ s = lskip(s); trim(s); return s; }

static int reg8Code(const char *low){
  if(!strcmp(low, "b")) return 0;
  if(!strcmp(low, "c")) return 1;
  if(!strcmp(low, "d")) return 2;
  if(!strcmp(low, "e")) return 3;
  if(!strcmp(low, "h")) return 4;
  if(!strcmp(low, "l")) return 5;
  if(!strcmp(low, "(hl)")) return 6;
  if(!strcmp(low, "a")) return 7;
  return -1;
}
/* condition code of an operand in condition position: the register
   name "c" also parses as OP_REG8, so it is accepted as carry there */
static int condOf(Op *o){
  if(o->kind == OP_COND) return o->reg;
  if(o->kind == OP_REG8 && o->reg == 1) return 3; /* c = carry */
  return -1;
}
static int pairCode(const char *low){
  if(!strcmp(low, "bc")) return 0;
  if(!strcmp(low, "de")) return 1;
  if(!strcmp(low, "hl")) return 2;
  if(!strcmp(low, "sp")) return 3;
  return -1;
}
static int condCode(const char *low){
  if(!strcmp(low, "nz")) return 0;
  if(!strcmp(low, "z")) return 1;
  if(!strcmp(low, "nc")) return 2;
  if(!strcmp(low, "c")) return 3;
  return -1;
}

/* Evaluate an immediate expression: number | label | label+num | label-num.
   In pass 1 labels may be undefined -> returns 0 (syntax still checked). */
static int evalImm(const char *s, int pass, long *out, int line){
  char buf[256]; lowerCopy(buf, s, sizeof buf); /* only for digit test below */
  (void)buf;
  const char *p = s;
  long v;
  int n = parseNumber(p, &v);
  if(n > 0 && p[n] == 0){ *out = v; return 1; }
  if(n > 0) { /* number followed by junk */
    if(pass > 1) die("bad number", line); else { *out = v; return 1; }
    return 0;
  }
  if(!isIdentStart((unsigned char)*p)) return 0;
  const char *q = p;
  while(isIdentChar((unsigned char)*q)) q++;
  size_t nl = (size_t)(q - p);
  if(nl == 0 || nl >= 200) return 0;
  char name[256]; memcpy(name, p, nl); name[nl] = 0;
  lowerCopy(name, name, sizeof name); /* labels are stored lowercased */
  long delta = 0;
  if(*q == '+' || *q == '-'){
    long dv; int m = parseNumber(q, &dv);
    if(m <= 0) return 0;
    if(q[m] != 0) return 0;
    delta = dv;
  } else if(*q != 0) return 0;
  Label *L = findLabel(name);
  if(!L){ if(pass > 1){ fprintf(stderr, "smasm: line %d: undefined label '%s'\n", line, name); exit(1);} *out = delta; return 1; }
  *out = L->addr + delta;
  return 1;
}

static Op classify(const char *raw, int pass, int line){
  Op op; memset(&op, 0, sizeof op); op.kind = OP_INVALID;
  char buf[512]; lowerCopy(buf, raw, sizeof buf);
  char *s = opTrim(buf);
  /* sp+e8 forms */
  if(s[0] == 's' && s[1] == 'p' && (s[2] == '+' || s[2] == '-')){
    long v; int n = parseNumber(s + 2, &v);
    if(n > 0 && s[2 + n] == 0){ op.kind = OP_SPOFF; op.spoff = v; return op; }
    die("bad sp offset", line);
  }
  if(!strcmp(s, "(hl)")){ op.kind = OP_MEMHL; op.reg = 6; return op; }
  if(!strcmp(s, "(hl+)")){ op.kind = OP_MEMHLINC; return op; }
  if(!strcmp(s, "(hl-)")){ op.kind = OP_MEMHLDEC; return op; }
  if(!strcmp(s, "(bc)")){ op.kind = OP_MEMBC; return op; }
  if(!strcmp(s, "(de)")){ op.kind = OP_MEMDE; return op; }
  if(!strcmp(s, "(c)")){ op.kind = OP_MEMC; return op; }
  int rc = reg8Code(s);
  if(rc >= 0 && rc != 6){ op.kind = OP_REG8; op.reg = rc; return op; }
  int pc = pairCode(s);
  if(pc >= 0){ op.kind = OP_PAIR; op.reg = pc; return op; }
  if(!strcmp(s, "af")){ op.kind = OP_AF; op.reg = 3; return op; }
  int cc = condCode(s);
  if(cc >= 0){ op.kind = OP_COND; op.reg = cc; return op; }
  if(s[0] == '(' && s[strlen(s) - 1] == ')'){
    /* (expr) memory absolute */
    char inner[512]; size_t L = strlen(s);
    if(L < 2 || L - 2 >= sizeof inner) die("bad operand", line);
    memcpy(inner, s + 1, L - 2); inner[L - 2] = 0;
    long v;
    /* NOTE: inner needs original case for labels; buf was lowercased.
       Labels in our dialect are matched case-insensitively by lowering
       label definitions too (see defLabel call site). */
    if(!evalImm(inner, pass, &v, line)) die("bad memory operand", line);
    op.kind = OP_MEMIMM; op.imm = v; return op;
  }
  {
    long v;
    if(evalImm(s, pass, &v, line)){ op.kind = OP_IMM; op.imm = v; return op; }
  }
  die("unrecognized operand", line);
  return op;
}

/* split operands by commas at paren depth 0; fills opsRaw[] (pointers into buf). Returns count. */
static int splitOps(char *rest, char **opsRaw, int maxOps, int line){
  int depth = 0, n = 0;
  char *start = rest;
  for(char *p = rest; ; p++){
    if(*p == '(') depth++;
    else if(*p == ')') depth--;
    if(depth < 0) die("unbalanced parentheses", line);
    if((*p == ',' && depth == 0) || *p == 0){
      int last = (*p == 0);
      *p = 0;
      if(n >= maxOps) die("too many operands", line);
      opsRaw[n++] = start;
      if(last) break;
      start = p + 1;
    }
  }
  if(depth != 0) die("unbalanced parentheses", line);
  /* drop a single trailing empty (no operands) */
  if(n == 1 && opTrim(opsRaw[0])[0] == 0) return 0;
  for(int i = 0; i < n; i++) opsRaw[i] = opTrim(opsRaw[i]);
  return n;
}

/* ---------------- instruction encoding ---------------- */
typedef struct { uint8_t *out; int n; int cap; int emit; long addr; int section; int line; } Enc;
static void ebyte(Enc *e, int b){
  if(e->emit && e->section == SEC_ROM) romPut(e->addr + e->n, b);
  e->n++;
}
static void eword(Enc *e, long v){ ebyte(e, v & 0xFF); ebyte(e, (v >> 8) & 0xFF); }
static void badOp(Enc *e, const char *what){ fprintf(stderr, "smasm: line %d: bad operands for %s\n", e->line, what); exit(1); }

/* returns bytes emitted (same in both passes). */
static int encode(char *mn, Op *ops, int nops, Enc *e){
  int k;
  if(!strcmp(mn, "nop") && nops == 0){ ebyte(e, 0x00); return 1; }
  if(!strcmp(mn, "halt") && nops == 0){ ebyte(e, 0x76); return 1; }
  if(!strcmp(mn, "di") && nops == 0){ ebyte(e, 0xF3); return 1; }
  if(!strcmp(mn, "ei") && nops == 0){ ebyte(e, 0xFB); return 1; }
  if(!strcmp(mn, "cpl") && nops == 0){ ebyte(e, 0x2F); return 1; }
  if(!strcmp(mn, "scf") && nops == 0){ ebyte(e, 0x37); return 1; }
  if(!strcmp(mn, "ccf") && nops == 0){ ebyte(e, 0x3F); return 1; }
  if(!strcmp(mn, "ret")){
    if(nops == 0){ ebyte(e, 0xC9); return 1; }
    if(nops == 1 && condOf(&ops[0]) >= 0){ ebyte(e, 0xC0 | (condOf(&ops[0]) << 3)); return 1; }
    badOp(e, "ret");
  }
  if(!strcmp(mn, "ld")){
    if(nops != 2) badOp(e, "ld");
    Op *d = &ops[0], *s = &ops[1];
    if(d->kind == OP_PAIR && d->reg == 3 && s->kind == OP_PAIR && s->reg == 2){ ebyte(e, 0xF9); return 1; } /* ld sp,hl */
    if(d->kind == OP_PAIR && d->reg == 2 && s->kind == OP_SPOFF){ ebyte(e, 0xF8); ebyte(e, s->spoff & 0xFF); return 2; } /* ld hl,sp+e8 */
    if(d->kind == OP_PAIR && s->kind == OP_IMM){ ebyte(e, 0x01 | (d->reg << 4)); eword(e, s->imm); return 3; }
    if(d->kind == OP_REG8 && d->reg == 7 && s->kind == OP_MEMBC){ ebyte(e, 0x0A); return 1; }
    if(d->kind == OP_REG8 && d->reg == 7 && s->kind == OP_MEMDE){ ebyte(e, 0x1A); return 1; }
    if(d->kind == OP_REG8 && d->reg == 7 && s->kind == OP_MEMHLINC){ ebyte(e, 0x2A); return 1; }
    if(d->kind == OP_REG8 && d->reg == 7 && s->kind == OP_MEMHLDEC){ ebyte(e, 0x3A); return 1; }
    if(s->kind == OP_REG8 && s->reg == 7 && d->kind == OP_MEMBC){ ebyte(e, 0x02); return 1; }
    if(s->kind == OP_REG8 && s->reg == 7 && d->kind == OP_MEMDE){ ebyte(e, 0x12); return 1; }
    if(s->kind == OP_REG8 && s->reg == 7 && d->kind == OP_MEMHLINC){ ebyte(e, 0x22); return 1; }
    if(s->kind == OP_REG8 && s->reg == 7 && d->kind == OP_MEMHLDEC){ ebyte(e, 0x32); return 1; }
    if(d->kind == OP_REG8 && d->reg == 7 && s->kind == OP_MEMIMM){ ebyte(e, 0xFA); eword(e, s->imm); return 3; }
    if(s->kind == OP_REG8 && s->reg == 7 && d->kind == OP_MEMIMM){ ebyte(e, 0xEA); eword(e, d->imm); return 3; }
    {
      int dc = -1, sc = -1;
      if(d->kind == OP_REG8) dc = d->reg; else if(d->kind == OP_MEMHL) dc = 6;
      if(s->kind == OP_REG8) sc = s->reg; else if(s->kind == OP_MEMHL) sc = 6;
      if(dc >= 0 && sc >= 0 && !(dc == 6 && sc == 6)){ ebyte(e, 0x40 | (dc << 3) | sc); return 1; }
      if(dc >= 0 && s->kind == OP_IMM){ ebyte(e, 0x06 | (dc << 3)); ebyte(e, s->imm & 0xFF); return 2; }
    }
    badOp(e, "ld");
  }
  if(!strcmp(mn, "inc") || !strcmp(mn, "dec")){
    int inc = mn[0] == 'i';
    if(nops != 1) badOp(e, mn);
    Op *d = &ops[0];
    if(d->kind == OP_REG8){ ebyte(e, (inc ? 0x04 : 0x05) | (d->reg << 3)); return 1; }
    if(d->kind == OP_MEMHL){ ebyte(e, (inc ? 0x04 : 0x05) | (6 << 3)); return 1; }
    if(d->kind == OP_PAIR){ ebyte(e, (inc ? 0x03 : 0x0B) | (d->reg << 4)); return 1; }
    badOp(e, mn);
  }
  /* 8-bit ALU with explicit a operand: add/sub/and/or/xor/cp a, X */
  {
    static const struct { const char *mn; int base; int immop; } alu[] = {
      {"add", 0x80, 0xC6}, {"adc", 0x88, 0xCE}, {"sub", 0x90, 0xD6},
      {"sbc", 0x98, 0xDE}, {"and", 0xA0, 0xE6}, {"xor", 0xA8, 0xEE},
      {"or", 0xB0, 0xF6}, {"cp", 0xB8, 0xFE}, {NULL, 0, 0}
    };
    for(k = 0; alu[k].mn; k++) if(!strcmp(mn, alu[k].mn)){
      if(nops == 2 && ops[0].kind == OP_PAIR && ops[0].reg == 2 && ops[1].kind == OP_PAIR && !strcmp(mn, "add")){
        ebyte(e, 0x09 | (ops[1].reg << 4)); return 1; /* add hl,rr */
      }
      if(nops == 2 && ops[0].kind == OP_PAIR && ops[0].reg == 3 && (ops[1].kind == OP_SPOFF || ops[1].kind == OP_IMM) && !strcmp(mn, "add")){
        long v = ops[1].kind == OP_SPOFF ? ops[1].spoff : ops[1].imm;
        ebyte(e, 0xE8); ebyte(e, v & 0xFF); return 2; /* add sp,e8 */
      }
      if((nops == 2 && ops[0].kind == OP_REG8 && ops[0].reg == 7) || nops == 1){
        Op *s = nops == 2 ? &ops[1] : &ops[0]; /* "op a,X" and "op X" are both GB syntax */
        if(s->kind == OP_REG8){ ebyte(e, alu[k].base | s->reg); return 1; }
        if(s->kind == OP_MEMHL){ ebyte(e, alu[k].base | 6); return 1; }
        if(s->kind == OP_IMM){ ebyte(e, alu[k].immop); ebyte(e, s->imm & 0xFF); return 2; }
      }
      badOp(e, mn);
    }
  }
  if(!strcmp(mn, "jp")){
    if(nops == 1 && ops[0].kind == OP_PAIR && ops[0].reg == 2){ ebyte(e, 0xE9); return 1; }
    if(nops == 1 && ops[0].kind == OP_IMM){ ebyte(e, 0xC3); eword(e, ops[0].imm); return 3; }
    if(nops == 2 && condOf(&ops[0]) >= 0 && ops[1].kind == OP_IMM){ ebyte(e, 0xC2 | (condOf(&ops[0]) << 3)); eword(e, ops[1].imm); return 3; }
    badOp(e, "jp");
  }
  if(!strcmp(mn, "jr")){
    long rel;
    if(nops == 1 && ops[0].kind == OP_IMM){ rel = ops[0].imm - (e->addr + 2); ebyte(e, 0x18); ebyte(e, rel & 0xFF); return 2; }
    if(nops == 2 && condOf(&ops[0]) >= 0 && ops[1].kind == OP_IMM){ int cc = condOf(&ops[0]); rel = ops[1].imm - (e->addr + 2); ebyte(e, 0x20 | (cc << 3)); ebyte(e, rel & 0xFF); return 2; }
    badOp(e, "jr");
  }
  if(!strcmp(mn, "call")){
    if(nops == 1 && ops[0].kind == OP_IMM){ ebyte(e, 0xCD); eword(e, ops[0].imm); return 3; }
    if(nops == 2 && condOf(&ops[0]) >= 0 && ops[1].kind == OP_IMM){ ebyte(e, 0xC4 | (condOf(&ops[0]) << 3)); eword(e, ops[1].imm); return 3; }
    badOp(e, "call");
  }
  if(!strcmp(mn, "push") || !strcmp(mn, "pop")){
    int push = mn[1] == 'u';
    if(nops != 1) badOp(e, mn);
    Op *d = &ops[0]; int rr;
    if(d->kind == OP_PAIR) rr = d->reg; else if(d->kind == OP_AF) rr = 3; else badOp(e, mn);
    if(rr == 3 && d->kind == OP_PAIR) badOp(e, mn); /* sp invalid for push/pop */
    ebyte(e, (push ? 0xC5 : 0xC1) | (rr << 4));
    return 1;
  }
  if(!strcmp(mn, "ldh")){
    if(nops != 2) badOp(e, "ldh");
    Op *a = &ops[0], *b = &ops[1];
    if(a->kind == OP_MEMIMM && b->kind == OP_REG8 && b->reg == 7){ ebyte(e, 0xE0); ebyte(e, a->imm & 0xFF); return 2; }
    if(b->kind == OP_MEMIMM && a->kind == OP_REG8 && a->reg == 7){ ebyte(e, 0xF0); ebyte(e, b->imm & 0xFF); return 2; }
    if(a->kind == OP_MEMC && b->kind == OP_REG8 && b->reg == 7){ ebyte(e, 0xE2); return 1; }
    if(b->kind == OP_MEMC && a->kind == OP_REG8 && a->reg == 7){ ebyte(e, 0xF2); return 1; }
    badOp(e, "ldh");
  }
  {
    static const struct { const char *mn; int base; } cb[] = {
      {"sla", 0x20}, {"srl", 0x38}, {"rl", 0x10}, {"rr", 0x18}, {NULL, 0}
    };
    for(k = 0; cb[k].mn; k++) if(!strcmp(mn, cb[k].mn)){
      if(nops != 1) badOp(e, mn);
      Op *d = &ops[0]; int rc;
      if(d->kind == OP_REG8) rc = d->reg; else if(d->kind == OP_MEMHL) rc = 6; else badOp(e, mn);
      ebyte(e, 0xCB); ebyte(e, cb[k].base | rc);
      return 2;
    }
  }
  fprintf(stderr, "smasm: line %d: unknown mnemonic '%s'\n", e->line, mn);
  exit(1);
  return 0;
}

/* ---------------- directives ---------------- */
static int isDirective(const char *mn){ return mn[0] == '.'; }

static void processDirective(char *mn, char *rest, int pass, int line){
  if(!strcmp(mn, ".org")){
    long v;
    if(!evalImm(opTrim(rest), 1, &v, line)) die("bad .org", line);
    setOrg(v);
    return;
  }
  if(!strcmp(mn, ".section")){
    char *s = opTrim(rest);
    if(!strcmp(s, "rom") || !strcmp(s, "text")) g_section = SEC_ROM;
    else if(!strcmp(s, "wram")) g_section = SEC_WRAM;
    else if(!strcmp(s, "data")) g_section = SEC_ROM; /* .dw -> rom; .cell -> wram (see processLine) */
    else die(".section expects rom|wram|text|data", line);
    return;
  }
  if(!strcmp(mn, ".db") && opTrim(rest)[0] == '"'){
    /* string literal: .db "TITLE" emits one byte per character */
    char *str = opTrim(rest) + 1;
    for(char *p = str; *p && *p != '"'; p++){
      int c = (unsigned char)*p;
      if(c == '\\' && p[1]){ p++; c = (unsigned char)*p; }
      if(pass == 2 && g_section == SEC_ROM) romPut(curOrg(), c);
      setOrg(curOrg() + 1);
    }
    return;
  }
  if(!strcmp(mn, ".db") || !strcmp(mn, ".dw")){
    int word = mn[2] == 'w';
    char *opsRaw[256];
    int n = splitOps(rest, opsRaw, 256, line);
    if(n == 0) die("empty .db/.dw", line);
    for(int i = 0; i < n; i++){
      long v;
      if(!evalImm(opsRaw[i], pass, &v, line)) die("bad .db/.dw value", line);
      if(pass == 2 && g_section == SEC_ROM){
        long a = curOrg();
        if(word){ romPut(a, v & 0xFF); romPut(a + 1, (v >> 8) & 0xFF); }
        else romPut(a, v & 0xFF);
      }
      setOrg(curOrg() + (word ? 2 : 1));
    }
    return;
  }
  if(!strcmp(mn, ".ds")){
    long v;
    if(!evalImm(opTrim(rest), 1, &v, line)) die("bad .ds", line);
    if(v < 0) die("negative .ds", line);
    long a = curOrg();
    if(pass == 2 && g_section == SEC_ROM) romEnsure(a + v - 1);
    if(g_section == SEC_ROM && a + v > g_romHigh) g_romHigh = a + v;
    setOrg(a + v);
    return;
  }
  if(!strcmp(mn, ".checksum")){
    if(g_section != SEC_ROM) die(".checksum only in rom section", line);
    if(pass == 2){ g_hdrChkPos = curOrg(); romPut(curOrg(), 0); }
    setOrg(curOrg() + 1);
    return;
  }
  if(!strcmp(mn, ".globalchecksum")){
    if(g_section != SEC_ROM) die(".globalchecksum only in rom section", line);
    if(pass == 2){ g_globChkPos = curOrg(); romPut(curOrg(), 0); romPut(curOrg() + 1, 0); }
    setOrg(curOrg() + 2);
    return;
  }
  fprintf(stderr, "smasm: line %d: unknown directive '%s'\n", line, mn);
  exit(1);
}

/* ---------------- main assembly loop ---------------- */
static void processLine(char *line, int pass, int lineno){
  char *s = line;
  /* strip comment */
  char *semi = strchr(s, ';');
  if(semi) *semi = 0;
  trim(s);
  s = lskip(s);
  if(*s == 0) return;
  /* ".cell" (one zero, writable word emitted by yuta for symbol cells):
   * the label (if any) lives in WRAM regardless of the current section,
   * and the ROM org is untouched. */
  {
    char *p = s, *q = p, *r = NULL;
    while(isIdentChar((unsigned char)*q)) q++;
    r = q;
    while(*r == ' ' || *r == '\t') r++;
    const char *rest0 = s;
    char cellName[256]; cellName[0] = 0;
    if(q > p && *r == ':'){
      size_t nl = (size_t)(q - p);
      if(nl >= sizeof cellName) die("label too long", lineno);
      memcpy(cellName, p, nl); cellName[nl] = 0;
      rest0 = lskip(r + 1);
    }
    if(!strncmp(rest0, ".cell", 5) && (rest0[5] == 0 || rest0[5] == ' ' || rest0[5] == '\t')){
      if(pass == 1 && cellName[0]){
        char low[256]; lowerCopy(low, cellName, sizeof low);
        defLabel(low, g_orgWram, lineno);
      }
      g_orgWram += 2;
      return;
    }
  }
  /* label definition? */
  if(isIdentStart((unsigned char)*s)){
    char *p = s;
    while(isIdentChar((unsigned char)*p)) p++;
    char *q = p;
    while(*q == ' ' || *q == '\t') q++;
    if(*q == ':'){
      char name[256]; size_t nl = (size_t)(q - s);
      if(nl >= sizeof name) die("label too long", lineno);
      memcpy(name, s, nl); name[nl] = 0;
      /* labels matched case-insensitively (operands are lowercased) */
      char low[256]; lowerCopy(low, name, sizeof low);
      if(pass == 1) defLabel(low, curOrg(), lineno);
      s = lskip(q + 1);
      if(*s == 0) return;
    }
  }
  /* directive? */
  if(*s == '.'){
    char *p = s;
    while(*p && *p != ' ' && *p != '\t') p++;
    char mn[64]; size_t ml = (size_t)(p - s);
    if(ml >= sizeof mn) die("directive too long", lineno);
    memcpy(mn, s, ml); mn[ml] = 0;
    char lowmn[64]; lowerCopy(lowmn, mn, sizeof lowmn);
    processDirective(lowmn, p, pass, lineno);
    return;
  }
  /* instruction */
  {
    char *p = s;
    while(*p && *p != ' ' && *p != '\t') p++;
    char mnraw[64]; size_t ml = (size_t)(p - s);
    if(ml >= sizeof mnraw) die("mnemonic too long", lineno);
    memcpy(mnraw, s, ml); mnraw[ml] = 0;
    char mn[64]; lowerCopy(mn, mnraw, sizeof mn);
    if(isDirective(mn)) die("directive in wrong place", lineno);
    char *rest = lskip(p);
    char *opsRaw[16];
    int nops = splitOps(rest, opsRaw, 16, lineno);
    Op ops[16];
    for(int i = 0; i < nops; i++){
      /* operands are lowercased before classification: labels are
         therefore case-insensitive throughout the dialect. */
      char low[512]; lowerCopy(low, opsRaw[i], sizeof low);
      /* classify needs to copy again; give it its own buffer via static thread-local-ish: */
      static char opbuf[512];
      strncpy(opbuf, low, sizeof opbuf - 1); opbuf[sizeof opbuf - 1] = 0;
      ops[i] = classify(opbuf, pass, lineno);
    }
    Enc e; memset(&e, 0, sizeof e);
    e.emit = (pass == 2); e.section = g_section; e.addr = curOrg(); e.line = lineno;
    int len = encode(mn, ops, nops, &e);
    if(g_section == SEC_ROM && e.addr + len > g_romHigh) g_romHigh = e.addr + len;
    setOrg(e.addr + len);
  }
}

static char **readAllLines(const char *path, int *nOut){
  FILE *f = fopen(path, "rb");
  if(!f){ fprintf(stderr, "smasm: cannot open '%s'\n", path); exit(1); }
  int cap = 1024, n = 0;
  char **lines = xmalloc(sizeof(char*) * cap);
  char *buf = NULL; size_t bufcap = 0; ssize_t r;
  /* getline is POSIX; emulate with fgets chunks if needed -- use getline (glibc ok with -std=gnu11 default in caller) */
  while((r = getline(&buf, &bufcap, f)) >= 0){
    if(n >= cap){ cap *= 2; lines = xrealloc(lines, sizeof(char*) * cap); }
    lines[n++] = xstrdup(buf);
  }
  free(buf);
  fclose(f);
  *nOut = n;
  return lines;
}

int main(int argc, char **argv){
  const char *input = NULL, *output = NULL;
  for(int i = 1; i < argc; i++){
    if(!strcmp(argv[i], "-o")){ if(++i >= argc){ fprintf(stderr, "smasm: -o needs an argument\n"); return 2; } output = argv[i]; }
    else if(argv[i][0] == '-' && argv[i][1]){ fprintf(stderr, "smasm: unknown option '%s'\n", argv[i]); return 2; }
    else if(!input) input = argv[i];
    else { fprintf(stderr, "smasm: multiple inputs\n"); return 2; }
  }
  if(!input){ fprintf(stderr, "usage: smasm [-o OUT.gb] FILE.asm\n"); return 2; }
  if(!output) output = "a.gb";

  int nlines = 0;
  char **lines = readAllLines(input, &nlines);
  for(int pass = 1; pass <= 2; pass++){
    g_section = SEC_ROM; g_orgRom = 0; g_orgWram = 0xC000;
    for(int i = 0; i < nlines; i++){ char *copy = xstrdup(lines[i]); processLine(copy, pass, i + 1); free(copy); }
  }
  /* final ROM size: power of two >= 32 KiB */
  size_t sz = 0x8000;
  while(sz < (size_t)g_romHigh) sz *= 2;
  romEnsure((long)sz - 1);
  /* header checksum over 0x134..0x14C */
  if(g_hdrChkPos >= 0){
    int x = 0;
    for(long i = 0x134; i <= 0x14C; i++) x = x - g_rom[i] - 1;
    g_rom[g_hdrChkPos] = (uint8_t)x;
  }
  if(g_globChkPos >= 0){
    uint32_t sum = 0;
    for(size_t i = 0; i < sz; i++){ if((long)i == g_globChkPos || (long)i == g_globChkPos + 1) continue; sum += g_rom[i]; }
    g_rom[g_globChkPos] = (uint8_t)(sum >> 8);
    g_rom[g_globChkPos + 1] = (uint8_t)(sum & 0xFF);
  }
  FILE *f = fopen(output, "wb");
  if(!f){ fprintf(stderr, "smasm: cannot write '%s'\n", output); return 1; }
  fwrite(g_rom, 1, sz, f);
  fclose(f);
  return 0;
}
