// nonregular.m
// Chevalley generators of Lie(X), X simple of rank 2, in characteristic 0,
// for a torus embedding T_X < T that need not be regular: L0 = C_G(T_X) is
// T together with the root groups of the roots vanishing on T_X, and Lie(X)
// is determined by T_X only up to L0.
//
//  1. One simple root element e_j is put in normal form: a sum x0 of root
//     vectors of G in the T_X-weight space of alpha_j with [Lie(L0), x0] the
//     whole weight space (open L0-orbit) and such that (x0, h_j) extends to
//     an sl2-triple; f_j is then unique.
//  2. The other pair (e_k, f_k) lies in the linear spaces cut out by the
//     Serre relations that are linear in them: [f_j, e_k] = 0,
//     ad(e_j)^(1-a) e_k = 0, and the same for f_k.
//  3. The remaining Serre relations are solved; what is left of L0 (the
//     stabiliser of x0) still acts, so coordinates are fixed to 1 or 0 one
//     at a time until the solution scheme is finite with a rational point.
// Any solution is a subalgebra of type X with the given torus (Serre's
// theorem); the search for it involves choices, the result is checked.

forward NFPickPoint;
function NFPickPoint(J, depth)
    P := Generic(J);
    if 1 in J then return false, 0; end if;
    d := Dimension(J);
    if d eq 0 then
        pts := Variety(J);
        if #pts eq 0 then return false, 0; end if;
        return true, pts[1];
    end if;
    if depth gt 6 then return false, 0; end if;
    for a in [1..Rank(P)] do for val in [1, 0] do
        J2 := J + ideal< P | P.a - val >;
        if 1 in J2 then continue; end if;
        if Dimension(J2) ge d then continue; end if;
        ok, pt := NFPickPoint(J2, depth + 1);
        if ok then return true, pt; end if;
    end for; end for;
    return false, 0;
end function;

// S over Q; returns a list with one root map (root of X -> <E, F>), the h_j, a report
function NFSolveRank2NR(S, QX, emb)
    Q := S`Q; L := S`L; F := S`F;
    rk := Q`rank; n := Q`n; N := #Q`pos; NX := #QX`pos;
    assert QX`rank eq 2;
    r := emb[1]; lam := emb[2];
    im := func< v | [ &+[ v[i]*r[i][s] : i in [1..rk] ] : s in [1..2] ] >;
    CX := NFCartanRows(QX);
    wt := func< g | [ &+[ g[j]*(ZZ!CX[j][s]) : j in [1..2] ] : s in [1..2] ] >;
    hX := [ &+[ (F!lam[s][i])*L.(2*N+i) : i in [1..rk] ] : s in [1..2] ];
    sp := func< g | [ L.(Q`idx[v]) : v in Q`roots | im(v) eq wt(g) ] >;      // basis of the weight space of the root g of X
    l0 := [ L.(2*N+i) : i in [1..rk] ] cat [ L.(Q`idx[v]) : v in Q`roots | im(v) eq [0,0] ];
    V := VectorSpace(F, n);
    vec := func< x | V!Eltseq(x) >;
    simple := [ [1,0], [0,1] ];
    neg := func< g | [ -c : c in g ] >;
    report := Sprintf("dim C(T_X) = %o; weight spaces of the simple roots have dimensions %o", #l0, [ #sp(g) : g in simple ]);
    for j in [1,2] do
        k := 3 - j;
        Wj := sp(simple[j]); Wjm := sp(neg(simple[j]));
        // step 1: x0 with an open L0-orbit and an sl2-triple, as few root vectors as possible
        found := false;
        for size in [1..#Wj] do
            for T in Subsets({1..#Wj}, size) do
                x0 := &+[ Wj[i] : i in T ];
                if Dimension(sub< V | [ vec(b*x0) : b in l0 ] >) ne #Wj then continue; end if;
                A := Matrix(F, [ Eltseq(x0*y) : y in Wjm ]);
                ok, sol := IsConsistent(A, vec(hX[j]));
                if not ok then continue; end if;
                f0 := &+[ sol[i]*Wjm[i] : i in [1..#Wjm] ];
                if hX[j]*f0 ne -2*f0 then continue; end if;
                found := true; break;
            end for;
            if found then break; end if;
        end for;
        if not found then continue; end if;
        ej := x0; fj := f0;
        report cat:= Sprintf("; e_%o put in normal form with %o root vectors, stabiliser in C(T_X) of dimension %o", j, #[ c : c in Eltseq(ej) | c ne 0 ],
            #l0 - #Wj);
        // step 2: linear conditions on e_k, f_k
        a := ZZ!CX[k][j];                 // <alpha_k, alpha_j^vee>
        Wk := sp(simple[k]); Wkm := sp(neg(simple[k]));
        cond := function(W, x, y)         // {w in span W : [x,w] = 0, ad(y)^(1-a) w = 0}
            rows := [];
            for w in W do
                z := w; for t in [1..1-a] do z := y*z; end for;
                Append(~rows, Eltseq(x*w) cat Eltseq(z));
            end for;
            K := Kernel(Matrix(F, rows));
            return [ &+[ b[i]*W[i] : i in [1..#W] ] : b in Basis(K) ];
        end function;
        U := cond(Wk, fj, ej); Um := cond(Wkm, ej, fj);
        report cat:= Sprintf("; e_%o, f_%o lie in spaces of dimensions %o, %o", k, k, #U, #Um);
        if #U eq 0 or #Um eq 0 then continue; end if;
        // step 3
        s := #U; t := #Um;
        P := PolynomialRing(F, s + t);
        SC := Q`SC;
        br := function(x, y)
            z := [ P!0 : i in [1..n] ];
            for u in SC do
                if x[u[1]] ne 0 and y[u[2]] ne 0 then z[u[3]] +:= u[4]*x[u[1]]*y[u[2]]; end if;
            end for;
            return z;
        end function;
        ek := [ &+[ P.i*Eltseq(U[i])[c] : i in [1..s] ] : c in [1..n] ];
        fk := [ &+[ P.(s+i)*Eltseq(Um[i])[c] : i in [1..t] ] : c in [1..n] ];
        ejP := [ P!c : c in Eltseq(ej) ]; fjP := [ P!c : c in Eltseq(fj) ];
        b := ZZ!CX[j][k];                 // <alpha_j, alpha_k^vee>
        z := br(ek, fk); hk := Eltseq(hX[k]);
        eqs := [ z[c] - hk[c] : c in [1..n] | z[c] - hk[c] ne 0 ];
        z := ejP; for u in [1..1-b] do z := br(ek, z); end for;
        eqs cat:= [ c : c in z | c ne 0 ];
        z := fjP; for u in [1..1-b] do z := br(fk, z); end for;
        eqs cat:= [ c : c in z | c ne 0 ];
        J := ideal< P | eqs >;
        Groebner(J);
        report cat:= Sprintf("; Serre relations: solution scheme of dimension %o", (1 in J) select -1 else Dimension(J));
        ok, pt := NFPickPoint(J, 0);
        if not ok then continue; end if;
        ev := func< x | L![ Evaluate(c, [ pt[i] : i in [1..s+t] ]) : c in x ] >;
        gens := AssociativeArray();
        gens[simple[j]] := ej; gens[neg(simple[j])] := fj;
        gens[simple[k]] := ev(ek); gens[neg(simple[k])] := ev(fk);
        // all root elements, following the structure constants of X
        sc := AssociativeArray();
        for u in QX`SC do
            key := <u[1], u[2]>;
            if not IsDefined(sc, key) then sc[key] := []; end if;
            Append(~sc[key], <u[3], u[4]>);
        end for;
        img := [ L!0 : i in [1..2*NX] ];
        defined := {};
        for i in [1..2*NX] do
            if IsDefined(gens, QX`roots[i]) then img[i] := gens[QX`roots[i]]; Include(~defined, i); end if;
        end for;
        while #defined lt 2*NX do
            progress := false;
            for i in defined do for i2 in defined do
                if IsDefined(sc, <i, i2>) and #sc[<i, i2>] eq 1 then
                    g := sc[<i, i2>][1][1];
                    if g le 2*NX and g notin defined then
                        img[g] := (img[i]*img[i2])/sc[<i, i2>][1][2];
                        Include(~defined, g); progress := true;
                    end if;
                end if;
            end for; end for;
            assert progress;
        end while;
        // check: every bracket of the Chevalley basis of X
        full := img cat hX;
        for u in Keys(sc) do
            assert full[u[1]]*full[u[2]] eq &+[ w[2]*full[w[1]] : w in sc[u] ];
        end for;
        m := AssociativeArray();
        for i in [1..NX] do m[QX`roots[i]] := < img[i], img[NX+i] >; end for;
        report cat:= "; all Chevalley relations of X hold";
        return [* m *], hX, report;
    end for;
    return [* *], hX, report cat "; no solution found";
end function;
