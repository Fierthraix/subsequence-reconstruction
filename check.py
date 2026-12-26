"""Exact cross-checks using literal binary strings and direct deletion."""
from itertools import combinations
from math import comb

def words(k,h):
    for A in combinations(range(k+h),k):
        yield ''.join('a' if x in A else 'b' for x in range(k+h))

def grid(w):
    return tuple(tuple(i<j for j,b in enumerate(w) if b=='b') for i,a in enumerate(w) if a=='a')

def literal(w,m,n):
    return {u for u in [''.join(w[i] for i in ix) for ix in combinations(range(len(w)),m+n)]
            if u.count('a')==m}

def minors(w,m,n):
    G=grid(w)
    return {tuple(tuple(G[i][j] for j in J) for i in I)
        for I in combinations(range(len(G)),m)
        for J in combinations(range(len(G[0])),n)}

def check():
    seen_count=cases=links=0
    for k in range(1,10):
        for h in range(1,11-k):
            for m in range(k//2+1,k+1):
                for n in range(h//2+1,h+1):
                    seen=set()
                    for w in words(k,h):
                        D=frozenset(literal(w,m,n))
                        assert D not in seen
                        seen.add(D)
                        assert {grid(u) for u in D}==minors(w,m,n)
                        links+=len(D)
                    assert len(seen)==comb(k+h,k)
                    seen_count+=len(seen)
                    cases+=1
    print(cases,'choices of counts and strict majority quotas through total length 10')
    print(seen_count,'word and quota tests;',links,'distinct subword incidences')
    print('No collisions. Literal deletion and matrix selection agree.')
    for k in range(1,7):
        m=k//2
        assert literal('ab'*k,m,m)==literal('ba'*k,m,m)==set(words(m,m))
    print('Alternating counterexamples at the lower balanced quota verified through 6.')
def characterize(k,h,m,n):
    return (k<2*m and h<2*n) or (k<=2*m and n==h) or (h<=2*n and m==k)

def split_word(k,h,x):
    return 'a'*x+'b'+'a'*(k-x)+'b'*(h-1)

def collision(k,h,m,n):
    if 2*m<k or (2*m==k and n<h):
        x=m if 2*m<k else m-1
        return split_word(k,h,x),split_word(k,h,x+1)
    assert 2*n<h or (2*n==h and m<k)
    w,v=collision(h,k,n,m)
    swap=str.maketrans('ab','ba')
    return w.translate(swap),v.translate(swap)

def all_quotas():
    unique=ambiguous=0
    tests=0
    for k in range(1,10):
        for h in range(1,11-k):
            for m in range(k+1):
                for n in range(h+1):
                    decks={frozenset(literal(w,m,n)) for w in words(k,h)}
                    tests+=comb(k+h,k)
                    ok=len(decks)==comb(k+h,k)
                    assert ok==characterize(k,h,m,n),(k,h,m,n,len(decks))
                    if ok:
                        unique+=1
                    else:
                        ambiguous+=1
                        w,v=collision(k,h,m,n)
                        assert w!=v and sorted(w)==sorted(v)==list('a'*k+'b'*h)
                        assert literal(w,m,n)==literal(v,m,n)
    print(tests,'total word and quota combinations including zero quotas')
    print(unique,'injective and',ambiguous,'noninjective parameter choices through length 10')
    print('Exact classification and explicit counterexamples verified on this range.')

def prefix_deck(w,m,n):
    # Greedily match the first letter, then recurse with a smaller quota.
    if m==0 or n==0:
        return {'a'*m+'b'*n} if w.count('a')>=m and w.count('b')>=n else set()
    result=set()
    if 'a' in w:
        result.update('a'+u for u in prefix_deck(w.partition('a')[2],m-1,n))
    if 'b' in w:
        result.update('b'+u for u in prefix_deck(w.partition('b')[2],m,n-1))
    return result

def diagonal():
    for k in range(1,8):
        m=k//2+1
        seen=set()
        for w in words(k,k):
            S=prefix_deck(w,m,m)
            if k<=4:
                assert S==literal(w,m,m)
            seen.add(frozenset(S))
        assert len(seen)==comb(2*k,k)
        print('k =',k,'quota =',m,'different decks =',len(seen))

def tight():
    for m in range(2,10):
        k=2*m-1
        def source(z):
            return 'a'*z+'b'+'a'*(k-1-z)+'b'*(k-1-z)+'a'+'b'*z
        one='a'*(m-1)+'ba'+'b'*(m-1)
        D=prefix_deck(source(m-1),m,m)
        E=prefix_deck(source(m-2),m,m)
        assert E<D and D-E=={one} and len(D)==m*m+1
        sub=lambda w: {w[:i]+w[i+1:] for i in range(len(w))}
        assert sub(one)<=set().union(*(sub(w) for w in E))
    print('Single differing subsequence and equality below full length checked for quotas 2 to 9.')

if __name__=='__main__':
    check()
    all_quotas()
    diagonal()
    tight()
