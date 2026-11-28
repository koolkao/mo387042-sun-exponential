import itertools, math, sys
B=int(sys.argv[1])
primes=[2,3,5,7,11,13]
def smooth(S):
    out=[(1,(0,)*len(S))]
    for i,p in enumerate(S):
        new=[]
        for v,e in out:
            k=0; w=v
            while w<=B:
                ee=list(e); ee[i]=k; new.append((w,tuple(ee))); w*=p; k+=1
        out=new
    return [(v,e) for v,e in out if v>=2]
sols=set()
for r in (1,2,3):
    for S in itertools.combinations(primes,r):
        L=smooth(S)
        for (x,ex),(y,ey) in itertools.product(L,L):
            # need z with: for each i: x*ez_i = y*ex_i + z*ey_i
            # take i with ex_i or ey_i: solve using index0 if possible
            for z,ez in L:
                if z==x: continue
                if all(x*ez[i]==y*ex[i]+z*ey[i] for i in range(r)):
                    sols.add((x,y,z))
print(sorted(sols))
