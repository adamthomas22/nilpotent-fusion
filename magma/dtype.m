// dtype.m
// Factors of type D_n.  Classes of sums (or products) of root elements over
// independent sets taken from a restricted list of positive roots:
//   roots of height at most 2 (these reach every class in odd characteristic:
//   the count is compared with the number of admissible partitions), and in
//   characteristic 2 also the extra roots of the eminent representatives W_l
//   of Korhonen-Stewart-Thomas, Table 1.
// Own invariant: Jordan blocks on the natural module and Lie(X), derived
// series of the centraliser, Jordan blocks on one half-spin module (this
// separates the two classes with the same very even partition), and in
// characteristic 2 Hesselink's index.

// integral matrices of a highest weight module, as a right module
function NFModuleQ(QX, hw)
    rho := HighestWeightRepresentation(QX`QL, hw);
    B := QX`QB; n := #B;
    M := [ Matrix(QQ, rho(b)) : b in B ];
    for X in M do assert forall{ c : c in Eltseq(X) | Denominator(c) eq 1 }; end for;
    sgn := 0;
    for t in QX`SC do
        comm := M[t[1]]*M[t[2]] - M[t[2]]*M[t[1]];
        if comm ne 0 then
            img := Matrix(QQ, rho(B[t[1]]*B[t[2]]));
            if comm eq img then sgn := 1; else assert comm eq -img; sgn := -1; end if;
            break;
        end if;
    end for;
    return [ sgn*X : X in M ];
end function;

function NFTypeDRootList(QX, p)
    n := QX`rank;
    list := [ g : g in QX`pos | &+g le 2 ];
    if p eq 2 then
        for k in [4..n] do
            // D_k on the last k nodes; W_l(k), (k+1)/2 < l < k, and its image under the graph automorphism
            off := n - k;
            for l in [1..k-1] do
                if 2*l le k+1 then continue; end if;
                for last in [n-1, n] do
                    g := [ 0 : i in [1..n] ];
                    g[last] := 1;
                    for i in [2*l-k-1..k-2] do g[off+i] := 1; end for;
                    if g in QX`pos and g notin list then Append(~list, g); end if;
                end for;
            end for;
        end for;
    end if;
    return list;
end function;

// number of nilpotent SO(2n)-orbits in good characteristic, zero orbit excluded
function NFTypeDCount(n)
    c := 0;
    for lam in Partitions(2*n) do
        if exists{ m : m in Set(lam) | IsEven(m) and IsOdd(#[ x : x in lam | x eq m ]) } then continue; end if;
        c +:= forall{ m : m in lam | IsEven(m) } select 2 else 1;
    end for;
    return c - 1;
end function;

// nilpotent classes; HS = integral half-spin matrices, J = invariant form on the natural module
function NFTypeDClasses(S, QX, rootmap, HS, J : MaxG := 3)
    p := S`p; F := S`F;
    SX := NFPSetup(QX, p);
    HSp := [ ChangeRing(M, GF(p)) : M in HS ];
    list := NFTypeDRootList(QX, p);
    keys := [* *]; elts := [* *];
    for s in NFIndependentSubsets(list, QX`rank) do
        if #s eq 0 then continue; end if;
        idx := [ QX`idx[list[i]] : i in s ];
        ex := &+[ SX`L.j : j in idx ];
        key := < NFInvariant(SX, ex), NFJordan(&+[ HSp[j] : j in idx ]) >;
        if p eq 2 then key := < key[1], key[2], NFHesselinkChi("B", J, NFVMatrix(SX, ex)) >; end if;
        k := 0;
        for j in [1..#keys] do if keys[j] eq key then k := j; break; end if; end for;
        if k ne 0 and #elts[k] ge MaxG then continue; end if;
        eg := &+[ rootmap[list[i]][1] : i in s ];
        if k eq 0 then Append(~keys, key); Append(~elts, [ eg ]); else Append(~elts[k], eg); end if;
    end for;
    nat := [ "[" cat NFJordanString(key[1][1]) cat "]" cat (p eq 2 select "{" cat NFChiString(key[3]) cat "}" else "") : key in keys ];
    out := [* *];
    for j in [1..#keys] do
        same := [ i : i in [1..#keys] | nat[i] eq nat[j] ];
        label := nat[j];
        if #same gt 1 then
            // canonical numbering of classes with equal natural data: by the remaining invariants
            ord := Sort(same, func< a, b | Sprint(keys[a]) lt Sprint(keys[b]) select -1 else 1 >);
            label cat:= "#" cat IntegerToString(Index(ord, j));
        end if;
        Append(~out, <label, keys[j], elts[j], []>);
    end for;
    return out;
end function;

// unipotent classes: products of root elements, same lists; gel: own positive root -> element of G
function UTypeD(URef, QX, UQX, HS, J, gel : MaxG := 3)
    U := URef`U; p := U`S`p;
    UX := NFUSetup(NFPSetup(QX, p), UQX);
    EHS := [ ChangeRing(NFExpQ(HS[j]), GF(p)) : j in [1..#QX`pos] ];
    I := EHS[1]^0;
    list := NFTypeDRootList(QX, p);
    keys := [* *]; elts := [* *];
    for s in NFIndependentSubsets(list, QX`rank) do
        if #s eq 0 then continue; end if;
        idx := [ QX`idx[list[i]] : i in s ];
        ux := NFUProduct(UX, idx);
        hs := I; for j in idx do hs := hs*EHS[j]; end for;
        key := < NFUInvariant(UX, ux), NFJordan(hs - I) >;
        if p eq 2 then key := < key[1], key[2], NFUEpsilon(J, ux[1] - UX`IV) >; end if;
        k := 0;
        for j in [1..#keys] do if keys[j] eq key then k := j; break; end if; end for;
        if k ne 0 and #elts[k] ge MaxG then continue; end if;
        u := <U`IV, U`IA>;
        for i in s do u := <u[1]*gel[list[i]][1], u[2]*gel[list[i]][2]>; end for;
        if k eq 0 then Append(~keys, key); Append(~elts, [* u *]); else Append(~elts[k], u); end if;
    end for;
    nat := [ "[" cat NFJordanString(key[1][1]) cat "]" cat (p eq 2 select "{eps " cat NFChiString(key[3]) cat "}" else "") : key in keys ];
    out := [* *];
    for j in [1..#keys] do
        same := [ i : i in [1..#keys] | nat[i] eq nat[j] ];
        label := nat[j];
        if #same gt 1 then
            ord := Sort(same, func< a, b | Sprint(keys[a]) lt Sprint(keys[b]) select -1 else 1 >);
            label cat:= "#" cat IntegerToString(Index(ord, j));
        end if;
        labs := { NFURecognise(URef, u) : u in elts[j] };
        if #labs ne 1 then printf "  NOTE (unipotent): own class %o meets several G-classes: %o\n", label, labs; end if;
        Append(~out, <label, elts[j][1]>);
    end for;
    return out;
end function;
