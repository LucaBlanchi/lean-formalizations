#!/usr/bin/env python3
"""Independent exact Fraction validation of MJM §§6.2.1–6.2.2.
The Lean kernel separately checks all rational identities and PSD proofs.
No external Python packages or numerical tolerances are used.
"""
from fractions import Fraction as F
import json,math,functools
class S:
 Rational=F
s=S()
one=[1]*8
A=[[(s.Rational(3,2),[[1,1,1,1,0,0,0,0]]),(1,[[-1,1,-1,1,0,2,0,2],[0,-1,1,0,0,-1,1,0]])],
   [(1,[[1,0,0,-1,2,1,1,0]]),(s.Rational(1,2),[[-1,0,-1,0,0,1,0,1]])],
   [(1,[[1,0,0,-1,2,1,1,0]]),(s.Rational(1,2),[[-1,-1,0,0,0,0,1,1]])],
   [(s.Rational(3,4),[[0,1,0,1,0,1,0,1],[0,-1,1,0,0,-1,1,0]])]]
B=[[(1,[[-2,-1,-1,0,-1,0,0,1]]),(s.Rational(3,4),[[0,0,-1,-1,2,2,1,1]]),(s.Rational(1,4),[[0,0,1,1,0,0,1,1]])],
   [(1,[[-2,-1,-1,0,-1,0,0,1]]),(s.Rational(3,4),[[0,-1,2,1,-1,-2,1,0]]),(s.Rational(1,4),[[0,-1,0,-1,1,0,1,0]])],
   [(1,[[0,1,1,2,1,2,2,3]]),(s.Rational(3,4),[[0,-1,0,-1,1,0,1,0]]),(s.Rational(1,4),[[0,-1,2,1,-1,-2,1,0]])],
   [(1,[[0,3,-1,2,-1,2,-2,1]]),(s.Rational(3,4),[[0,0,1,1,0,0,1,1]]),(s.Rational(1,4),[[0,0,-1,-1,2,2,1,1]])]]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def zero():return [[F(0) for j in range(8)]for i in range(8)]
def outer(v):return [[x*y for y in v]for x in v]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def scale(c,A):return [[c*x for x in a]for a in A]
def build(groups):
 M=zero();terms=[]
 for eig,vecs in groups:
  eig=F(eig);us=[];group=zero()
  for v in vecs:
   u=list(map(F,v))
   for w in us:
    c=dot(u,w)/dot(w,w);u=[a-c*b for a,b in zip(u,w)]
   assert dot(u,u)>0
   us.append(u)
   den=math.lcm(*[z.denominator for z in u]);ints=[int(z*den)for z in u];g=functools.reduce(math.gcd,map(abs,ints));u=[z//g for z in ints];coef=eig/dot(u,u);terms.append((coef,u));group=add(group,scale(coef,outer(u)))
  # Independently compute V(V^T V)^-1 V^T for each eigenspace.
  G=[[F(dot(v,w))for w in vecs]for v in vecs]
  if len(G)==1:inv=[[1/G[0][0]]]
  else:
   assert len(G)==2
   a,b=G[0];c,d=G[1];det=a*d-b*c;assert det!=0;inv=[[d/det,-b/det],[-c/det,a/det]]
  P=[[sum(vecs[a][i]*inv[a][b]*vecs[b][j]for a in range(len(vecs))for b in range(len(vecs)))for j in range(8)]for i in range(8)]
  assert group==scale(eig,P)
  M=add(M,group)
 return M,terms
# Paper bit index1 is the last coordinate in binary input order.
phases=[[1]*8]+[[(-1)**((j>>i)&1)for j in range(8)]for i in range(3)]
Es=[outer(p)for p in phases]
res={}
for name,groups,f in [('andor',A,lambda x:bool(x[0] and(x[1] or x[2]))),('residual',B,lambda x:bool((x[0]and x[1])or(not x[0]and not x[1]and x[2])))]:
 data=[build(g) for g in groups]; Ms=[m for m,t in data]
 target=scale(F(1,4),functools.reduce(add,Es,zero()))
 assert functools.reduce(add,Ms,zero())==target,(name,'sum')
 final=functools.reduce(add,([[(E[i][j]*M[i][j])for j in range(8)]for i in range(8)]for E,M in zip(Es,Ms)),zero())
 vals=[f(tuple((j>>(2-i))&1 for i in range(3))) for j in range(8)]
 assert all(final[i][j]==0 for i in range(8)for j in range(8)if vals[i]!=vals[j]),(name,'cross')
 assert all(final[i][i]==1 for i in range(8)),(name,'diagonal')
 print(name+': exact positive rank-one decompositions, initial Gram identity, cross-output orthogonality and unit diagonals PASS')
 res[name]={'truth_code':sum(int(v)<<i for i,v in enumerate(vals)),'terms':[[{'coefficient':str(c),'vector':[int(z)for z in v]}for c,v in t] for M,t in data],'matrices':[[[str(M[i][j])for j in range(8)]for i in range(8)]for M in Ms]}
# The JSON export is an optional development convenience, not used by Lean.
if __name__=='__main__':
 import sys
 if len(sys.argv)>1: open(sys.argv[1],'w').write(json.dumps(res,indent=2)+'\n')
