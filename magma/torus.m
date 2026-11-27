// torus.m
// A simple subgroup X of G whose maximal torus T_X is regular in G, given by
// the characters of Lie(G)|X and V_min|X:
//   (1) all embeddings of T_X in T, as two cocharacters of T;
//   (2) Chevalley generators of Lie(X) in the T_X-weight spaces, from the
//       Serre relations (characteristic p with all structure constants of X
//       invertible).
// Weights of X are written as pairings with the simple coroots of X.

// weights with multiplicity of the Weyl module of highest weight hw
function NFWeylWeights(QX, hw)
    rho := HighestWeightRepresentation(QX`QL, hw);
    r := QX`rank; N := #QX`pos;
    H := [ Matrix(QQ, rho(QX`QB[2*N+i])) : i in [1..r] ];
    assert forall{ h : h in H | IsDiagonal(h) };
    return [ [ ZZ!H[i][j][j] : i in [1..r] ] : j in [1..Nrows(H[1])] ];
end function;

function NFCartanRows(Q)        // C[i][j] = <alpha_i, alpha_j^vee> as a rational matrix
    r := Q`rank;
    return Matrix(QQ, [ [ Q`cartan[i][j] : j in [1..r] ] : i in [1..r] ]);
end function;

forward NFTorusRec;
procedure NFTorusRec(k, rv, counts, ~sols, data)
    order := data[1]; newroots := data[2]; cand := data[3]; target := data[4]; rk := data[5]; rX := data[6];
    if k gt rk then Append(~sols, rv); return; end if;
    for w in cand do
        rv2 := rv; rv2[order[k]] := w;
        c2 := counts; ok := true;
        for v in newroots[k] do
            im := [ &+[ v[i]*rv2[i][s] : i in [1..rk] ] : s in [1..rX] ];
            if not IsDefined(target, im) then ok := false; break; end if;
            n := IsDefined(c2, im) select c2[im] + 1 else 1;
            if n gt target[im] then ok := false; break; end if;
            c2[im] := n;
        end for;
        if ok then NFTorusRec(k+1, rv2, c2, ~sols, data); end if;
    end for;
end procedure;

// adjHW: highest weights whose Weyl characters sum to the character of Lie(G)|X
// vHW:   the same for V_min|X (compared up to duality)
// order: the simple roots of G in an order in which each is joined to an earlier one
// Returns the embeddings r (r[i] = restriction of alpha_i) for which 2 rho^vee of X is dominant.
forward NFTorusSearchW;
function NFTorusSearch(Q, QX, adjHW, vHW, order)
    a, b := NFTorusSearchW(Q, QX, &cat[ NFWeylWeights(QX, hw) : hw in adjHW ], &cat[ NFWeylWeights(QX, hw) : hw in vHW ], order);
    return a, b;
end function;

// the same with the weights of Lie(G)|X and V_min|X given as lists (with multiplicity)
// Regular := false allows roots of G vanishing on T_X (C_G(T_X) larger than T)
function NFTorusSearchW(Q, QX, wts, vt, order : Regular := true)
    rk := Q`rank; rX := QX`rank;
    assert #wts eq Q`n;
    zero := [ 0 : i in [1..rX] ];
    nz := #[ w : w in wts | w eq zero ];
    if Regular then assert nz eq rk; else assert nz ge rk; end if;     // regular: C_G(T_X) = T
    target := AssociativeArray();
    for w in wts do
        if w ne zero then target[w] := (IsDefined(target, w) select target[w] else 0) + 1; end if;
    end for;
    if nz gt rk then target[zero] := nz - rk; end if;
    CX := NFCartanRows(QX);
    c := Solution(Transpose(CX), Vector(QQ, [ 2 : i in [1..rX] ]));     // 2 rho^vee = sum c_j alpha_j^vee
    ht := func< w | &+[ c[j]*w[j] : j in [1..rX] ] >;
    cand := [ w : w in Keys(target) | ht(w) ge 0 ];
    newroots := [];
    for k in [1..rk] do
        allowed := { order[j] : j in [1..k] };
        Append(~newroots, [ v : v in Q`roots | v[order[k]] ne 0 and forall{ i : i in [1..rk] | v[i] eq 0 or i in allowed } ]);
    end for;
    sols := [];
    counts := AssociativeArray();
    NFTorusRec(1, [ zero : i in [1..rk] ], counts, ~sols, <order, newroots, cand, target, rk, rX>);
    // the cocharacters lie in the coroot lattice, and V_min restricts correctly
    C := NFCartanRows(Q);
    N := #Q`pos;
    HV := [ Q`VQ[2*N+i] : i in [1..rk] ];
    assert forall{ h : h in HV | IsDiagonal(h) };
    vw := [ [ ZZ!HV[i][j][j] : i in [1..rk] ] : j in [1..Nrows(HV[1])] ];
    good := [];
    for r in sols do
        lam := [];
        okay := true;
        for s in [1..rX] do
            m := Solution(Transpose(C), Vector(QQ, [ r[i][s] : i in [1..rk] ]));
            if exists{ x : x in Eltseq(m) | Denominator(x) ne 1 } then okay := false; end if;
            Append(~lam, [ x : x in Eltseq(m) ]);
        end for;
        if not okay then continue; end if;
        res := [ [ &+[ ZZ!lam[s][i]*mu[i] : i in [1..rk] ] : s in [1..rX] ] : mu in vw ];
        neg := [ [ -x : x in w ] : w in res ];
        if Sort(res) eq Sort(vt) or Sort(neg) eq Sort(vt) then
            Append(~good, <r, [ [ ZZ!x : x in l ] : l in lam ]>);
        end if;
    end for;
    return good, #sols;
end function;

// Torus embeddings from V_min alone, for X of rank 2: each simple coroot of X
// is a cocharacter of T whose pairings with the weights of V_min are known;
// the first is taken dominant and the second runs over a Weyl group orbit.
// vt: weights of V_min|X with multiplicity (pairings with the two simple coroots).
function NFTorusSearchV(Q, QX, vt : Bound := 3)
    rk := Q`rank; N := #Q`pos;
    assert QX`rank eq 2;
    C := NFCartanRows(Q);
    HV := [ Q`VQ[2*N+i] : i in [1..rk] ];
    vw := [ [ ZZ!HV[i][j][j] : i in [1..rk] ] : j in [1..Nrows(HV[1])] ];
    // cocharacter with pairings n_i = <alpha_i, lambda>, as coordinates in the simple coroots
    coroot := function(nv)
        m := Solution(Transpose(C), Vector(QQ, nv));
        return [ x : x in Eltseq(m) ];
    end function;
    pair := func< l, mu | &+[ l[i]*mu[i] : i in [1..rk] ] >;
    dom := [ [], [] ];
    for nv in CartesianPower({0..Bound}, rk) do
        v := [ nv[i] : i in [1..rk] ];
        l := coroot(v);
        if exists{ x : x in l | Denominator(x) ne 1 } then continue; end if;
        vals := Sort([ pair(l, mu) : mu in vw ]);
        for s in [1,2] do
            if vals eq Sort([ w[s] : w in vt ]) or vals eq Sort([ -w[s] : w in vt ]) then Append(~dom[s], v); end if;
        end for;
    end for;
    out := [];
    for d1 in dom[1] do
        l1 := coroot(d1);
        for d2 in dom[2] do
            orbit := { d2 }; frontier := [ d2 ];
            while #frontier gt 0 do
                nxt := [];
                for v in frontier do
                    for j in [1..rk] do
                        w := [ v[i] - ZZ!C[i][j]*v[j] : i in [1..rk] ];
                        if w notin orbit then Include(~orbit, w); Append(~nxt, w); end if;
                    end for;
                end for;
                frontier := nxt;
            end while;
            for v in orbit do
                l2 := coroot(v);
                res := Sort([ [ pair(l1, mu), pair(l2, mu) ] : mu in vw ]);
                if res eq Sort(vt) then
                    Append(~out, < [ [ d1[i], v[i] ] : i in [1..rk] ], [ [ ZZ!x : x in l1 ], [ ZZ!x : x in l2 ] ] >);
                end if;
            end for;
        end for;
    end for;
    return out, dom;
end function;