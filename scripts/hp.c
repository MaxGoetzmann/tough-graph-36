// Exhaustive Hamiltonian path search (bitmask DFS with connectivity + dead-end pruning).
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t u64;
int n; u64 nbm[64]; long long nodes=0;
static int reach_all(u64 rem, int cur){ // is rem ∪ {cur} connected starting from cur (cur adj into rem)
  u64 seen = (u64)1<<cur, fr = seen; u64 tgt = rem | seen;
  while(fr){ int u=__builtin_ctzll(fr); fr&=fr-1; u64 nw = nbm[u] & tgt & ~seen; seen|=nw; fr|=nw; }
  return seen==tgt;
}
int path[64];
int dfs(int cur, u64 rem, int depth){
  nodes++;
  if(!rem){ return 1; }
  if(!reach_all(rem,cur)) return 0;
  // dead ends: vertices in rem with <=1 neighbours in rem∪{cur}... a vertex w in rem with no rem-neighbours
  // and not adjacent to cur: impossible. vertices with exactly one neighbour in rem∪{cur} must be the final endpoint.
  int ends=0; u64 r=rem;
  while(r){ int w=__builtin_ctzll(r); r&=r-1; int d=__builtin_popcountll(nbm[w]&(rem|((u64)1<<cur))); if(d<=1){ if(++ends>1) return 0; } }
  u64 c = nbm[cur] & rem;
  while(c){ int w=__builtin_ctzll(c); c&=c-1; path[depth]=w; if(dfs(w, rem&~((u64)1<<w), depth+1)) return 1; }
  return 0;
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); fscanf(f,"%d",&n);
  for(int i=0;i<n;i++){ nbm[i]=0; for(int k=0;k<4;k++){int x; fscanf(f,"%d",&x); nbm[i]|=(u64)1<<x;} }
  u64 all = (n==64)?~0ULL:(((u64)1<<n)-1);
  for(int s=0;s<n;s++){ path[0]=s; if(dfs(s, all&~((u64)1<<s),1)){ printf("HAM PATH from %d:",s); for(int i=0;i<n;i++)printf(" %d",path[i]); printf("\n"); return 0;} }
  printf("NO Hamiltonian path. nodes=%lld\n",nodes); return 0;
}
