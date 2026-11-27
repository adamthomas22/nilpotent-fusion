// product.m
// Own data (roots, Cartan matrix, structure constants) of a direct product of
// simple types, in the format of NFQSetup.  Root order: all simple roots,
// then the other positive roots, then the negatives in the same order.
// Basis order: roots, then the simple coroots.

// facs[i] = <QX of the factor, offset of its simple roots>
function NFProductQ(QXs)
    r := &+[ X`rank : X in QXs ];
    offs := [ &+[ Integers() | QXs[j]`rank : j in [1..i-1] ] : i in [1..#QXs] ];
    emb := func< i, g | [ (k gt offs[i] and k le offs[i] + #g) select g[k - offs[i]] else 0 : k in [1..r] ] >;
    simple := &cat[ [ emb(i, g) : g in QXs[i]`pos | &+g eq 1 ] : i in [1..#QXs] ];
    others := &cat[ [ emb(i, g) : g in QXs[i]`pos | &+g gt 1 ] : i in [1..#QXs] ];
    pos := simple cat others;
    roots := pos cat [ [ -c : c in a ] : a in pos ];
    idx := AssociativeArray();
    for j in [1..#roots] do idx[roots[j]] := j; end for;
    N := #pos; n := 2*N + r;
    SC := [];
    for i in [1..#QXs] do
        X := QXs[i]; NX := #X`pos;
        mp := func< k | k le 2*NX select idx[emb(i, X`roots[k])] else 2*N + offs[i] + (k - 2*NX) >;
        for t in X`SC do Append(~SC, <mp(t[1]), mp(t[2]), mp(t[3]), t[4]>); end for;
    end for;
    cartan := DiagonalJoin(< Matrix(ZZ, [ [ X`cartan[a][b] : b in [1..X`rank] ] : a in [1..X`rank] ]) : X in QXs >);
    name := &cat[ (i gt 1 select "+" else "") cat QXs[i]`name : i in [1..#QXs] ];
    PQ := rec< NFQFmt | name := name, rank := r, pos := pos, roots := roots, idx := idx, n := n, SC := SC, cartan := cartan >;
    return PQ, [* <QXs[i], offs[i]> : i in [1..#QXs] *];
end function;

// the root map of one factor from a root map of the product
function NFFactorRootMap(m, fac, r)
    X := fac[1]; off := fac[2];
    out := AssociativeArray();
    for g in X`pos do
        out[g] := m[[ (k gt off and k le off + #g) select g[k - off] else 0 : k in [1..r] ]];
    end for;
    return out;
end function;

// weights with multiplicity of a tensor product of Weyl modules, one highest weight per factor
function NFProductWeights(QXs, hws)
    out := [ [] ];
    for i in [1..#QXs] do
        if forall{ c : c in hws[i] | c eq 0 } then
            W := [ [ 0 : k in [1..QXs[i]`rank] ] ];
        else
            W := NFWeylWeights(QXs[i], hws[i]);
        end if;
        out := [ a cat w : a in out, w in W ];
    end for;
    return out;
end function;
