"""Direct finite hitting-set check of the two table entries p=5 and p=7."""
from functools import cache


def check(p):
    n=p*(p-1)+3
    edges=[tuple(a+i*d for i in range(p)) for d in range(1,(n-1)//(p-1)+1)
           for a in range(1,n-(p-1)*d+1)]
    incident=[0]*(n+1)
    masks=[sum(1<<x for x in edge) for edge in edges]
    for i,edge in enumerate(edges):
        for x in edge:
            incident[x] |= 1<<i

    @cache
    def possible(live,left):
        if not live: return True
        if not left: return False
        occupied=count=0
        pending=live
        while pending:
            bit=pending&-pending
            i=bit.bit_length()-1
            if not occupied&masks[i]:
                occupied |= masks[i]
                count += 1
                if count>left: return False
            pending ^= bit
        first=(live&-live).bit_length()-1
        return any(possible(live & ~incident[x],left-1) for x in edges[first])
    assert not possible((1<<len(edges))-1,p+1)
    lower={p*i for i in range(1,p)}|{1,2}
    assert len(lower)==p+1 and all(lower.intersection(edge) for edge in edges if edge[-1]<n)
    print(f"p={p}, first impossible board {n}, {possible.cache_info().currsize} states checked")


if __name__=='__main__':
    for prime in (5,7): check(prime)
