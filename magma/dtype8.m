// dtype8.m
// Nilpotent and unipotent classes of a factor X of type D_n (used for D8 < E8),
// with invariants computed only on the natural module.
//
// Odd characteristic.  A class is given by its partition; a very even
// partition belongs to two classes.
//   Partitions that are not very even: sums (products) of root elements over
//   independent sets of roots of height at most 2; the number of partitions
//   found is compared with the number of admissible ones.
//   Very even partitions 2*mu: the regular elements of the Levi subalgebras
//   of type mu inside the two subalgebras A_(n-1) = <alpha_1..alpha_(n-2),
//   alpha_(n-1) or alpha_n>.
//
// Characteristic 2.  Hesselink's classification in the form of
// Korhonen-Stewart-Thomas, arXiv:2105.04347, Lemma 2.4 and Tables 1, 3:
//   nilpotent:  V = sum W(m_i)^(a_i) + sum W_(l_j)(n_j), with (n_j), (l_j),
//               (n_j - l_j) strictly decreasing and (n_j + 1)/2 < l_j <= n_j;
//   unipotent:  V = sum W(m_i)^(a_i) + sum V(2n_j)^(b_j), n_j distinct, b_j <= 2,
//               sum b_j even.
// Representatives are orthogonal sums of blocks on consecutive coordinates:
//   W(m):                 e_{eps_1 - eps_2} + ... + e_{eps_(m-1) - eps_m};
//   W_l(m):               the same plus e_{eps_(2l-m-1) + eps_m};
//   V(2a) + V(2b), a>=b:  the product over the roots of W_(a+1)(a+b), in that order.
// Every normal form is taken, so the list is complete; that distinct normal
// forms give distinct invariants (Jordan blocks and Hesselink's index on the
// natural module) is checked.  An O(V)-class is two classes of X exactly when
// it has no summand W_l or V and all m_i are even; its two halves are the
// representative and its image under the graph automorphism.
//
// The two classes with the same data on V are marked ' and '' : the one
// marked ' meets the subalgebra A_(n-1) singled out by the caller (for
// D8 < E8: the A7 that lies in a Levi subalgebra E7 of E8, as in Lawther 2009;
// the other A7 is a Levi subalgebra of E8).

// eps_i - eps_j (s = -1) or eps_i + eps_j (s = 1), i < j, in simple-root coordinates of D_n
function NFDEps(n, i, j, s)
    g := [ 0 : k in [1..n] ];
    for k in [i..j-1] do g[k] +:= 1; end for;
    if s eq 1 then
        for k in [j..n-1] do g[k] +:= 2; end for;
        g[n] +:= 1; g[n-1] -:= 1;
    end if;
    return g;
end function;

function NFDSigma(g)
    n := #g; h := g; h[n-1] := g[n]; h[n] := g[n-1];
    return h;
end function;

// block on the coordinates a+1..a+m; l = 0: W(m); l > 0: W_l(m)
function NFDBlockRoots(n, a, m, l)
    R := [ NFDEps(n, a+i, a+i+1, -1) : i in [1..m-1] ];
    if l gt 0 then Append(~R, NFDEps(n, a+2*l-m-1, a+m, 1)); end if;
    return R;
end function;

forward NFDWlRec;
function NFDWlRec(remaining, last)
    out := [ [] ];
    for nn in [2..remaining] do
        for l in [1..nn] do
            if 2*l le nn+1 then continue; end if;
            if #last eq 2 and not (nn lt last[1] and l lt last[2] and nn-l lt last[1]-last[2]) then continue; end if;
            for tail in NFDWlRec(remaining - nn, <nn, l>) do
                Append(~out, [ <nn, l> ] cat tail);
            end for;
        end for;
    end for;
    return out;
end function;

function NFDWString(mu)
    s := "";
    for m in Reverse(Sort(SetToSequence(Set(mu)))) do
        a := #[ x : x in mu | x eq m ];
        if #s gt 0 then s cat:= "+"; end if;
        s cat:= "W(" cat IntegerToString(m) cat ")" cat (a gt 1 select "^" cat IntegerToString(a) else "");
    end for;
    return s;
end function;

// nilpotent normal forms in characteristic 2: <label, roots, two classes of X>
function NFDNilpotentForms2(n)
    out := [* *];
    for seq in NFDWlRec(n, <>) do
        N := &+[ Integers() | t[1] : t in seq ];
        for mu in (N eq n select [ [] ] else Partitions(n - N)) do
            if N eq 0 and #mu eq n then continue; end if;          // the zero element
            R := []; a := 0; lab := NFDWString(mu);
            for t in seq do
                R cat:= NFDBlockRoots(n, a, t[1], t[2]); a +:= t[1];
                if #lab gt 0 then lab cat:= "+"; end if;
                lab cat:= "W_" cat IntegerToString(t[2]) cat "(" cat IntegerToString(t[1]) cat ")";
            end for;
            for m in mu do R cat:= NFDBlockRoots(n, a, m, 0); a +:= m; end for;
            Append(~out, <lab, R, #seq eq 0 and forall{ m : m in mu | IsEven(m) }>);
        end for;
    end for;
    return out;
end function;

// unipotent normal forms in characteristic 2: <label, roots, two classes of X>
function NFDUnipotentForms2(n)
    out := [* *];
    // multisets of V(2k)^b, k distinct, b <= 2, sum b even, sum k*b <= n
    vs := [ [] ];
    for k in [1..n] do
        vs := [ v cat [ k : i in [1..b] ] : v in vs, b in [0..2] ];
    end for;
    vs := [ v : v in vs | IsEven(#v) and &+([ 0 ] cat v) le n ];
    for v in vs do
        N := &+([ 0 ] cat v);
        for mu in (N eq n select [ [] ] else Partitions(n - N)) do
            if N eq 0 and #mu eq n then continue; end if;          // the identity
            R := []; a := 0; lab := NFDWString(mu);
            w := Reverse(Sort(v));
            for k in Reverse(Sort(SetToSequence(Set(v)))) do
                b := #[ x : x in v | x eq k ];
                if #lab gt 0 then lab cat:= "+"; end if;
                lab cat:= "V(" cat IntegerToString(2*k) cat ")" cat (b gt 1 select "^2" else "");
            end for;
            for i in [1..#w div 2] do
                A := w[2*i-1]; B := w[2*i];
                R cat:= NFDBlockRoots(n, a, A+B, A+1); a +:= A+B;
            end for;
            for m in mu do R cat:= NFDBlockRoots(n, a, m, 0); a +:= m; end for;
            Append(~out, <lab, R, #v eq 0 and forall{ m : m in mu | IsEven(m) }>);
        end for;
    end for;
    return out;
end function;

// simple roots of the Levi subalgebra of type A given by a partition mu of n,
// inside A_(n-1) = <alpha_1..alpha_(n-1)>
function NFDLeviRoots(n, mu)
    cuts := { &+mu[1..j] : j in [1..#mu] };
    return [ [ (k eq i) select 1 else 0 : k in [1..n] ] : i in [1..n-1] | i notin cuts ];
end function;

NFDFmt := recformat< QX, UQX, J, prime1 >;
// J: invariant form on the natural module; prime1 = n-1 or n: the node
// completing alpha_1..alpha_(n-2) to the A_(n-1) marked '
function NFDSetup(QX, UQX, J, prime1)
    return rec< NFDFmt | QX := QX, UQX := UQX, J := J, prime1 := prime1 >;
end function;

function NFDPartitionLess(a, b)      // decreasing lexicographic order of Jordan types
    sa := &cat[ [ t[1] : i in [1..t[2]] ] : t in a ];
    sb := &cat[ [ t[1] : i in [1..t[2]] ] : t in b ];
    if sa eq sb then return 0; end if;
    return sa gt sb select -1 else 1;
end function;

// ---- nilpotent classes: list of <label, key, [elements of Lie(G)], []> -----
// key = < data on the natural module, "" or "'" or "''" >
function NFD8Classes(S, D, rootmap : MaxG := 2)
    p := S`p; QX := D`QX; n := QX`rank;
    SX := NFPSetup(QX, p);
    nat := func< R | &+[ SX`V[QX`idx[g]] : g in R ] >;
    geq := func< R | &+[ rootmap[g][1] : g in R ] >;
    t1 := D`prime1 eq n-1 select "'" else "''";         // roots inside <alpha_1..alpha_(n-1)>
    t2 := D`prime1 eq n-1 select "''" else "'";
    out := [* *];
    if p eq 2 then
        keys := [* *];
        for f in NFDNilpotentForms2(n) do
            R := f[2];
            M := nat(R);
            key := < NFJordan(M), NFHesselinkChi("B", D`J, M) >;
            assert forall{ k : k in keys | k ne key };
            Append(~keys, key);
            R2 := [ NFDSigma(g) : g in R ];
            if f[3] then
                assert forall{ g : g in R | g[n] eq 0 };
                Append(~out, <f[1] cat t1, <key, t1>, [ geq(R) ], []>);
                Append(~out, <f[1] cat t2, <key, t2>, [ geq(R2) ], []>);
            else
                Append(~out, <f[1], <key, "">, [ geq(R), geq(R2) ], []>);
            end if;
        end for;
        return out;
    end if;
    // odd characteristic
    veryeven := func< Jb | forall{ t : t in Jb | IsEven(t[1]) } >;
    keys := [* *]; elts := [* *];
    for mu in Partitions(n) do
        if exists{ m : m in mu | IsOdd(m) } then continue; end if;
        R := NFDLeviRoots(n, mu);
        Jb := NFJordan(nat(R));
        assert veryeven(Jb);
        Append(~keys, <Jb, t1>); Append(~elts, [ geq(R) ]);
        Append(~keys, <Jb, t2>); Append(~elts, [ geq([ NFDSigma(g) : g in R ]) ]);
    end for;
    // roots of height at most h, h = 2, 3, ..., until every partition is found
    for h in [2..n] do
        list := [ g : g in QX`pos | &+g le h ];
        for s in NFIndependentSubsets(list, n) do
            if #s eq 0 then continue; end if;
            R := [ list[i] : i in s ];
            if h gt 2 and forall{ g : g in R | &+g lt h } then continue; end if;
            Jb := NFJordan(nat(R));
            if veryeven(Jb) then continue; end if;
            key := < Jb, "" >;
            k := 0;
            for j in [1..#keys] do if keys[j] eq key then k := j; break; end if; end for;
            if k ne 0 and #elts[k] ge MaxG then continue; end if;
            if k eq 0 then Append(~keys, key); Append(~elts, [ geq(R) ]); else Append(~elts[k], geq(R)); end if;
        end for;
        if #keys eq NFTypeDCount(n) then break; end if;
    end for;
    assert #keys eq NFTypeDCount(n);
    ord := [ 1..#keys ];
    Sort(~ord, func< a, b | NFDPartitionLess(keys[a][1], keys[b][1]) ne 0 select NFDPartitionLess(keys[a][1], keys[b][1])
                           else (keys[a][2] lt keys[b][2] select -1 else 1) >);
    for j in ord do
        Append(~out, <"[" cat NFJordanString(keys[j][1]) cat "]" cat keys[j][2], keys[j], elts[j], []>);
    end for;
    return out;
end function;

// ---- unipotent classes: list of <label, element of G, label of the nilpotent
//      class of the sum over the same roots (characteristic 2; "" otherwise)> ----
function UD8Classes(URef, D, gel, nilcls : MaxG := 2)
    U := URef`U; p := U`S`p; QX := D`QX; n := QX`rank;
    SX := NFPSetup(QX, p);
    UX := NFUSetup(SX, D`UQX);
    I16 := UX`IV;
    nat := function(R)
        x := I16;
        for g in R do x := x*UX`XV[QX`idx[g]]; end for;
        return x - I16;
    end function;
    gprod := function(R)
        u := <U`IV, U`IA>;
        for g in R do u := <u[1]*gel[g][1], u[2]*gel[g][2]>; end for;
        return u;
    end function;
    t1 := D`prime1 eq n-1 select "'" else "''";
    t2 := D`prime1 eq n-1 select "''" else "'";
    out := [* *];
    if p eq 2 then
        // label of the nilpotent class of the sum over the roots R (tag given by the caller)
        nlabel := function(R, tg)
            M := &+[ SX`V[QX`idx[g]] : g in R ];
            k := < NFJordan(M), NFHesselinkChi("B", D`J, M) >;
            hits := [ c[1] : c in nilcls | c[2][1] eq k and (c[2][2] eq "" or c[2][2] eq tg) ];
            assert #hits eq 1;
            return hits[1];
        end function;
        keys := [* *];
        for f in NFDUnipotentForms2(n) do
            R := f[2];
            M := nat(R);
            key := < NFJordan(M), NFUEpsilon(D`J, M) >;
            assert forall{ k : k in keys | k ne key };
            Append(~keys, key);
            if f[3] then
                assert forall{ g : g in R | g[n] eq 0 };
                R2 := [ NFDSigma(g) : g in R ];
                Append(~out, <f[1] cat t1, gprod(R), nlabel(R, t1)>);
                Append(~out, <f[1] cat t2, gprod(R2), nlabel(R2, t2)>);
            else
                Append(~out, <f[1], gprod(R), nlabel(R, "")>);
            end if;
        end for;
        return out;
    end if;
    veryeven := func< Jb | forall{ t : t in Jb | IsEven(t[1]) } >;
    keys := [* *]; elts := [* *];
    for mu in Partitions(n) do
        if exists{ m : m in mu | IsOdd(m) } then continue; end if;
        R := NFDLeviRoots(n, mu);
        Jb := NFJordan(nat(R));
        assert veryeven(Jb);
        Append(~keys, <Jb, t1>); Append(~elts, [* gprod(R) *]);
        Append(~keys, <Jb, t2>); Append(~elts, [* gprod([ NFDSigma(g) : g in R ]) *]);
    end for;
    // roots of height at most h, h = 2, 3, ..., until every partition is found
    for h in [2..n] do
        list := [ g : g in QX`pos | &+g le h ];
        for s in NFIndependentSubsets(list, n) do
            if #s eq 0 then continue; end if;
            R := [ list[i] : i in s ];
            if h gt 2 and forall{ g : g in R | &+g lt h } then continue; end if;
            Jb := NFJordan(nat(R));
            if veryeven(Jb) then continue; end if;
            key := < Jb, "" >;
            k := 0;
            for j in [1..#keys] do if keys[j] eq key then k := j; break; end if; end for;
            if k ne 0 and #elts[k] ge MaxG then continue; end if;
            if k eq 0 then Append(~keys, key); Append(~elts, [* gprod(R) *]); else Append(~elts[k], gprod(R)); end if;
        end for;
        if #keys eq NFTypeDCount(n) then break; end if;
    end for;
    assert #keys eq NFTypeDCount(n);
    ord := [ 1..#keys ];
    Sort(~ord, func< a, b | NFDPartitionLess(keys[a][1], keys[b][1]) ne 0 select NFDPartitionLess(keys[a][1], keys[b][1])
                           else (keys[a][2] lt keys[b][2] select -1 else 1) >);
    for j in ord do
        lab := "[" cat NFJordanString(keys[j][1]) cat "]" cat keys[j][2];
        labs := { NFURecognise(URef, u) : u in elts[j] };
        if #labs ne 1 then printf "  NOTE (unipotent): own class %o meets several G-classes: %o\n", lab, labs; end if;
        Append(~out, <lab, elts[j][1], "">);
    end for;
    return out;
end function;
