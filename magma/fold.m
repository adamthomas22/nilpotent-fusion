// fold.m
// Fixed points of a diagram automorphism, possibly twisted by an involution
// of the torus, on a simply laced closed subsystem Psi of the roots of G.
//
//   simple : roots of G (integer sequences) forming a base of Psi
//   perm   : perm[i] = index of the image of simple[i] under the diagram automorphism
//   chi    : signs +1/-1 on the simple roots, invariant under perm; the
//            automorphism is  e_gamma -> chi(gamma) * sigma(e_gamma), sigma pinned
//   orbits : the orbits of perm on [1..#simple]; a root sum c_i simple[i]
//            restricts to the vector ( sum_{i in orbit} c_i )_orbits
//
// Returns: restricted root -> rational coordinates (basis Q`QB) of a fixed
// vector in the sum of the root spaces of the orbit, when one exists.
function NFFold(Q, simple, perm, chi, orbits)
    B := Q`QB; k := #simple;
    coords := func< x | Vector(QQ, Eltseq(x))*Q`QBinv >;
    M := Matrix(QQ, simple);
    psi := AssociativeArray();
    for v in Q`roots do
        ok, c := IsConsistent(M, Vector(QQ, v));
        if ok and forall{ x : x in Eltseq(c) | Denominator(x) eq 1 } then
            psi[v] := [ ZZ!x : x in Eltseq(c) ];
        end if;
    end for;
    fromc := func< c | [ &+[ c[i]*simple[i][j] : i in [1..k] ] : j in [1..Q`rank] ] >;
    image := function(v)
        c := psi[v]; d := [ 0 : i in [1..k] ];
        for i in [1..k] do d[perm[i]] := c[i]; end for;
        return fromc(d);
    end function;
    // structure constant N with [e_a, e_b] = N e_{a+b}
    Nc := function(a, b)
        x := coords(B[Q`idx[a]]*B[Q`idx[b]]);
        s := [ a[j] + b[j] : j in [1..Q`rank] ];
        return x[Q`idx[s]];
    end function;
    sgn := AssociativeArray();
    list := [ <&+psi[v], v> : v in Keys(psi) ];
    for s in [1, -1] do
        part := [ t : t in list | s*t[1] gt 0 ];
        Sort(~part, func< a, b | s*a[1] - s*b[1] >);
        for t in part do
            v := t[2];
            if s*t[1] eq 1 then sgn[v] := 1; continue; end if;
            done := false;
            for i in [1..k] do
                a := [ s*x : x in simple[i] ];
                d := [ v[j] - a[j] : j in [1..Q`rank] ];
                if not IsDefined(sgn, d) then continue; end if;
                N := Nc(a, d); assert N ne 0;
                N2 := Nc(image(a), image(d)); assert N2 ne 0;
                sgn[v] := sgn[d]*N2/N;
                done := true; break;
            end for;
            assert done;
        end for;
    end for;
    // sigma is an automorphism of the subalgebra spanned by Psi
    for a in Keys(psi) do for b in Keys(psi) do
        s := [ a[j] + b[j] : j in [1..Q`rank] ];
        if IsDefined(psi, s) then
            assert sgn[a]*sgn[b]*Nc(image(a), image(b)) eq Nc(a, b)*sgn[s];
        end if;
    end for; end for;
    chiv := func< v | &*[ chi[i]^psi[v][i] : i in [1..k] ] >;
    out := AssociativeArray();
    for v in Keys(psi) do
        vec := coords(B[Q`idx[v]]); c := 1; w := v;
        while true do
            c := c*chiv(w)*sgn[w]; w := image(w);
            if w eq v then break; end if;
            vec +:= c*coords(B[Q`idx[w]]);
        end while;
        if c ne 1 then assert c eq -1; continue; end if;      // no fixed vector on this orbit
        key := [ &+[ psi[v][i] : i in o ] : o in orbits ];
        if IsDefined(out, key) then
            assert out[key] eq vec or out[key] eq -vec;
        else
            out[key] := vec;
        end if;
    end for;
    return out;
end function;

// root elements of X in characteristic p from a fold: own positive root g of
// the type QX -> < element for sum g_j base[j], element for its negative >
function NFFoldRootMap(S, QX, fold, base)
    L := S`L; F := S`F;
    m := AssociativeArray();
    for g in QX`pos do
        key := [ &+[ g[j]*base[j][i] : j in [1..#base] ] : i in [1..#base[1]] ];
        m[g] := < L![ F!c : c in Eltseq(fold[key]) ], L![ F!c : c in Eltseq(fold[[ -x : x in key ]]) ] >;
    end for;
    return m;
end function;
