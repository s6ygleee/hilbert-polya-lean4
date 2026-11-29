import numpy as np, json
lam2=np.array([1.25,1.5,1.75,1.9,1.99,2.01,2.1,2.5,2.9,3.1,3.5,4,5,6])
lk=np.array([-0.257,0.617,1.514,2.191,2.575,2.645,2.979,4.716,6.454,7.400,9.291,11.696,16.209,19.602])*np.log(10)
A=lam2; L=np.log(A)
models={"a+b*A*logA":[np.ones_like(A),A*L],"a+b*A*logA+c*A":[np.ones_like(A),A*L,A],
        "a+b*A":[np.ones_like(A),A],"a+b*A^2":[np.ones_like(A),A**2],"a+b*A+c*logA":[np.ones_like(A),A,L],
        "a+b*A^{1/2}":[np.ones_like(A),A**0.5]}
out={}
m=A>=1.5
for k,cols in models.items():
    X=np.array(cols).T[m]; c,res,*_=np.linalg.lstsq(X,lk[m],rcond=None)
    r=lk[m]-X@c; out[k]={"coef":[round(x,4) for x in c],"max_resid":round(float(abs(r).max()),3)}
print(json.dumps(out,indent=1)); json.dump(out,open("fit.json","w"),indent=1)
