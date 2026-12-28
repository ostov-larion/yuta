/* gasm -- assembler driver for yuta output (x86-64 target).
 *
 * This is NOT part of the yuta compiler: it is the specialised assembler
 * for the x86_64 backend (the GB backend has smasm).  yuta knows no
 * architecture and prints assembly text in a minimal neutral spelling:
 *   labels        name:
 *   calls/rets    call <label> / ret        (+ raw target asm blocks and
 *                                            header/footer text from the
 *                                            backend library, verbatim)
 *   sections      .section text | .section data
 *   word data     .dw <expr>     (one machine word; inline after calls it
 *                                 is the parameter word read by ABI routines)
 *   zero word     .cell          (one zero, writable word)
 * gasm only adapts that spelling to GNU assembler syntax (.quad, .text,
 * .data) and hands the result to cc -nostdlib; all semantics (calling
 * convention, block layout) live in the backend library's asm routines.
 *
 * usage: gasm [-o OUT] input.asm     (without -o: GAS text to stdout)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <unistd.h>

static void *xmalloc(size_t n){ void *p = malloc(n ? n : 1); if(!p){ fprintf(stderr,"gasm: out of memory\n"); exit(1);} return p; }
static char *xstrdup(const char *s){ size_t n = strlen(s); char *p = xmalloc(n + 1); memcpy(p, s, n + 1); return p; }

static int isIdentStart(int c){ return isalpha((unsigned char)c) || c == '_' || c == '.'; }
static int isIdentChar(int c){ return isalnum((unsigned char)c) || c == '_' || c == '.'; }

/* Try to read "[label:] .dw expr" / "[label:] .cell" / ".section text|data"
 * from a trimmed line.  On a .dw/.cell match, fills labelOut ("" if none)
 * and exprOut (for .dw).  Returns 1=.dw 2=.cell 3=section-text 4=section-data 0=no. */
static int classify(char *line, char *labelOut, size_t labCap, char *exprOut, size_t exprCap){
  char *s = line;
  while(*s == ' ' || *s == '\t') s++;
  if(labelOut) labelOut[0] = 0;
  if(exprOut) exprOut[0] = 0;
  /* section markers (whole line) */
  if(!strcmp(s, ".section text")) return 3;
  if(!strcmp(s, ".section data")) return 4;
  /* optional label */
  char *p = s;
  char *q = p;
  if(isIdentStart((unsigned char)*p)){
    while(isIdentChar((unsigned char)*q)) q++;
    char *r = q;
    while(*r == ' ' || *r == '\t') r++;
    if(*r == ':'){
      size_t nl = (size_t)(q - p);
      if(nl >= labCap) nl = labCap - 1;
      memcpy(labelOut, p, nl); labelOut[nl] = 0;
      s = r + 1;
      while(*s == ' ' || *s == '\t') s++;
    }
  }
  if(!strncmp(s, ".dw", 3) && (s[3] == ' ' || s[3] == '\t' || s[3] == 0)){
    s += 3;
    while(*s == ' ' || *s == '\t') s++;
    /* trim trailing ws */
    char *e = s + strlen(s);
    while(e > s && (e[-1] == ' ' || e[-1] == '\t' || e[-1] == '\r' || e[-1] == '\n')) *--e = 0;
    snprintf(exprOut, exprCap, "%s", s);
    return 1;
  }
  if(!strcmp(s, ".cell") || !strncmp(s, ".cell ", 6) || !strncmp(s, ".cell\t", 6)) return 2;
  return 0;
}

static int translate(FILE *in, FILE *out, const char *srcName){
  char *line = NULL; size_t cap = 0; long lineno = 0;
  int modeData = 0; /* tracking only for diagnostics; translation is uniform */
  while(getline(&line, &cap, in) >= 0){
    lineno++;
    /* strip trailing newline for classification; keep a copy of original */
    char *work = xstrdup(line);
    size_t L = strlen(work);
    while(L > 0 && (work[L-1] == '\n' || work[L-1] == '\r')) work[--L] = 0;
    char lab[512], expr[4096];
    int k = classify(work, lab, sizeof lab, expr, sizeof expr);
    if(k == 3){ fputs(".text\n", out); modeData = 0; }
    else if(k == 4){ fputs(".data\n", out); modeData = 1; }
    else if(k == 1){
      if(expr[0] == 0){ fprintf(stderr, "gasm: %s:%ld: .dw without operand\n", srcName, lineno); free(work); free(line); return 1; }
      if(lab[0]) fprintf(out, "%s: .quad %s\n", lab, expr);
      else fprintf(out, ".quad %s\n", expr);
    }
    else if(k == 2){
      if(lab[0]) fprintf(out, "%s: .quad 0\n", lab);
      else fputs(".quad 0\n", out);
    }
    else fputs(line, out); /* verbatim: instructions, labels, library text */
    free(work);
    (void)modeData;
  }
  free(line);
  return 0;
}

static void usage(FILE *f){
  fprintf(f, "usage: gasm [-o OUT] input.asm\n");
  fprintf(f, "  assemble yuta output for x86_64: adapt neutral spelling to GAS and link with cc -nostdlib\n");
  fprintf(f, "  without -o, print the translated GAS text to stdout\n");
}

int main(int argc, char **argv){
  const char *input = NULL, *output = NULL;
  for(int i = 1; i < argc; i++){
    if(!strcmp(argv[i], "-o")){ if(++i >= argc){ usage(stderr); return 2; } output = argv[i]; }
    else if(!strcmp(argv[i], "--help") || !strcmp(argv[i], "-h")){ usage(stdout); return 0; }
    else if(argv[i][0] == '-' && argv[i][1]){ fprintf(stderr, "gasm: unknown option '%s'\n", argv[i]); usage(stderr); return 2; }
    else if(input){ fprintf(stderr, "gasm: multiple inputs\n"); usage(stderr); return 2; }
    else input = argv[i];
  }
  if(!input){ usage(stderr); return 2; }
  FILE *in = fopen(input, "rb");
  if(!in){ fprintf(stderr, "gasm: cannot open '%s'\n", input); return 1; }
  if(!output){
    int rc = translate(in, stdout, input);
    fclose(in);
    return rc;
  }
  /* mkstemp needs a mutable template ending in XXXXXX */
  char tmpl[64]; snprintf(tmpl, sizeof tmpl, "/tmp/gasmXXXXXX");
  int fd = mkstemp(tmpl);
  if(fd < 0){ fprintf(stderr, "gasm: cannot create temp file\n"); fclose(in); return 1; }
  char tmps[128]; snprintf(tmps, sizeof tmps, "%s.s", tmpl);
  if(rename(tmpl, tmps) != 0){ fprintf(stderr, "gasm: cannot rename temp file\n"); fclose(in); close(fd); return 1; }
  FILE *tf = fdopen(fd, "w");
  if(!tf){ fprintf(stderr, "gasm: cannot open temp file\n"); fclose(in); return 1; }
  int rc = translate(in, tf, input);
  fclose(tf); fclose(in);
  if(rc){ unlink(tmps); return rc; }
  char cmd[8192];
  snprintf(cmd, sizeof cmd, "cc -nostdlib -o '%s' '%s'", output, tmps);
  int crc = system(cmd);
  unlink(tmps);
  if(crc != 0){ fprintf(stderr, "gasm: assembler/linker failed\n"); return 1; }
  return 0;
}
