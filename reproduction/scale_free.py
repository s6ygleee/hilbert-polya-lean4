"""stationarity in the clock rho selects beta = 1.
Ideals of Z[i] of norm N (a(N) = #{a+bi: a>=0? one generator per ideal}); relation density per unit rho:
  n_beta(rho) d rho = sum_{N in [e^rho, e^{rho+d rho})} a(N) N^{-beta}.
Check: per-unit-rho counts in bins of width 0.5 for beta = 0.5, 1, 1.5, and for the all-index count sigma_1(N).
"""
import math, json
X=int(math.e**13)
a=[0]*(X+1)
r=int(X**0.5)+1
for x in range(0,r+1):
    for y in range(1,r+1):
        n=x*x+y*y
        if n<=X: a[n]+=1
sig=[0]*(X+1)
for d in range(1,X+1):
    for m in range(d,X+1,d): sig[m]+=d
out={}
for name,arr,betas in [("similarity a(N)",a,[0.5,1.0,1.5]),("all-index sigma_1(N)",sig,[1.0,2.0,2.5])]:
    for b in betas:
        rows=[]
        for k in range(4,26):
            lo,hi=math.e**(k*0.5),math.e**((k+1)*0.5)
            s=sum(arr[n]*n**(-b) for n in range(int(lo)+1,min(int(hi),X)+1))
            rows.append(round(s/0.5,4))
        out[f"{name}, beta={b}: density per unit rho, rho=2..12.5"]=rows
for k,v in out.items(): print(k,"\n   ",v[:3],"...",v[-3:])
json.dump(out,open("stat.json","w"),indent=1)
print("pi/4 =",round(math.pi/4,4)," pi^2/6 =",round(math.pi**2/6,4))
