// reference.m
// Recognition table for nilpotent orbits of Lie(G) in characteristic p:
// the invariant of each published representative.  V_min blocks (for E8: the
// blocks on Lie(G)) are compared with Stewart's tables.  Orbits not separated
// by the basic invariant (Jordan blocks on V_min and Lie(G), derived series
// of the centraliser C) are separated by further invariants of C, those of
// Korhonen-Stewart-Thomas, arXiv:2105.04347, Table 5:
//   first:  lower central series, dim Der(C) (ALG), dim [Der(C), Der(C)]
//           (ALG'), dimensions of the normalisers in Lie(G) of the terms of
//           the derived series of C (NDS);
//   then:   the dimension of the nilradical of C (NIL).
// That all orbits are separated is asserted.

NFRefFmt := recformat< S, labels, invs, extra, extra2 >;

function NFExpectedVmin(name, label, p)
    for row in NFTable4[name] do
        if row[1] eq label then
            other := "";
            for t in row[2] do
                if t[1] eq p then return t[2]; end if;
                if t[1] eq 0 then other := t[2]; end if;
            end for;
            return other;
        end if;
    end for;
    return "";
end function;

// a basis of Der(C) for the subalgebra C spanned by bas, as d x d matrices
// (row i: the image of the i-th basis element)
function NFDerBasis(L, bas)
    F := BaseRing(L); d := #bas;
    BM := Matrix(F, [ Eltseq(b) : b in bas ]);
    E, T := EchelonForm(BM);
    piv := [ Min(Support(E[i])) : i in [1..d] ];
    co := function(x)
        v := Vector(F, Eltseq(x));
        return Vector(F, [ v[c] : c in piv ])*T;
    end function;
    sc := [ [ co(bas[i]*bas[j]) : j in [1..d] ] : i in [1..d] ];
    supp := [ [ Support(sc[i][j]) : j in [1..d] ] : i in [1..d] ];
    // unknown x[(i-1)*d + a] = coefficient of c_a in D(c_i);
    // equations D([c_i,c_j]) - [D c_i, c_j] - [c_i, D c_j] = 0
    M := SparseMatrix(F, 0, d^2);
    nr := 0;
    for i in [1..d] do for j in [i+1..d] do
        rows := [ AssociativeArray() : k in [1..d] ];
        for m in supp[i][j] do
            for k in [1..d] do
                key := (m-1)*d + k;
                rows[k][key] := (IsDefined(rows[k], key) select rows[k][key] else F!0) + sc[i][j][m];
            end for;
        end for;
        for a in [1..d] do
            for k in supp[a][j] do
                key := (i-1)*d + a;
                rows[k][key] := (IsDefined(rows[k], key) select rows[k][key] else F!0) - sc[a][j][k];
            end for;
            for k in supp[i][a] do
                key := (j-1)*d + a;
                rows[k][key] := (IsDefined(rows[k], key) select rows[k][key] else F!0) - sc[i][a][k];
            end for;
        end for;
        for k in [1..d] do
            ks := [ c : c in Keys(rows[k]) | rows[k][c] ne 0 ];
            if #ks eq 0 then continue; end if;
            nr +:= 1;
            for c in ks do SetEntry(~M, nr, c, rows[k][c]); end for;
        end for;
    end for; end for;
    if nr eq 0 then
        return [ Matrix(F, d, d, [ (t eq s) select 1 else 0 : t in [1..d^2] ]) : s in [1..d^2] ];
    end if;
    N := NullspaceOfTranspose(M);
    return [ Matrix(F, d, d, Eltseq(b)) : b in Basis(N) ];
end function;

// < lower central series of C, dim Der(C), dim [Der(C),Der(C)], dim N(C^(i)) >
function NFExtraInvariant(S, e)
    L := S`L; F := S`F;
    K := Kernel(NFAd(S, e));
    bas := [ L!Eltseq(b) : b in Basis(K) ];
    d := #bas;
    C := sub< L | bas >;
    ls := [ d ]; D := C;
    while true do
        D2 := C*D;
        if Dimension(D2) eq Dimension(D) then break; end if;
        Append(~ls, Dimension(D2)); D := D2;
        if Dimension(D) eq 0 then break; end if;
    end while;
    DB := NFDerBasis(L, bas);
    W := sub< KMatrixSpace(F, d, d) | [ X*Y - Y*X : X in DB, Y in DB ] >;
    nds := []; D := C;
    while true do
        Append(~nds, Dimension(Normaliser(L, D)));
        D2 := D*D;
        if Dimension(D2) eq Dimension(D) or Dimension(D2) eq 0 then break; end if;
        D := D2;
    end while;
    return < ls, #DB, Dimension(W), nds >;
end function;

// dimension of the nilradical of C
function NFExtraInvariant2(S, e)
    L := S`L;
    K := Kernel(NFAd(S, e));
    C := sub< L | [ L!Eltseq(b) : b in Basis(K) ] >;
    return Dimension(Nilradical(C));
end function;

// Degree > 1 works over the field of p^Degree elements; the invariants are
// unchanged by field extension.
function NFReference(Q, p : Verbose := false, Degree := 1, Field := 0)
    S := NFPSetup(Q, p : Degree := Degree, Field := Field);
    labels := ["0"]; invs := [* NFInvariant(S, S`L!0) *]; reps := [* S`L!0 *];
    mismatches := [];
    for row in NFReps[Q`name] do
        if not NFRowApplies(row, p) then continue; end if;
        e := NFSum(S, row[2]);
        inv := NFInvariant(S, e);
        Append(~labels, row[1]); Append(~invs, inv); Append(~reps, e);
        expected := NFExpectedVmin(Q`name, row[1], p);
        got := NFJordanString(inv[1]);
        if expected ne got then Append(~mismatches, <row[1], expected, got>); end if;
        if Verbose then
            printf "%o p=%o %-10o Vmin %-18o ad %-40o DS %o\n", Q`name, p, row[1], got,
                NFJordanString(inv[2]), inv[3];
        end if;
    end for;
    extra := AssociativeArray(); extra2 := AssociativeArray();
    for i in [1..#labels] do
        grp := [ j : j in [1..#labels] | invs[j] eq invs[i] ];
        if #grp gt 1 then extra[i] := NFExtraInvariant(S, reps[i]); end if;
    end for;
    for i in Keys(extra) do
        grp := [ j : j in Keys(extra) | invs[j] eq invs[i] and extra[j] eq extra[i] ];
        if #grp gt 1 then extra2[i] := NFExtraInvariant2(S, reps[i]); end if;
    end for;
    for i in [1..#labels] do for j in [i+1..#labels] do
        assert invs[i] ne invs[j] or extra[i] ne extra[j] or extra2[i] ne extra2[j];
    end for; end for;
    return rec< NFRefFmt | S := S, labels := labels, invs := invs, extra := extra, extra2 := extra2 >, mismatches;
end function;

// the label of the G-orbit of a nilpotent element e
function NFRecognise(Ref, e)
    inv := NFInvariant(Ref`S, e);
    hits := [ i : i in [1..#Ref`labels] | Ref`invs[i] eq inv ];
    if #hits gt 1 then
        ex := NFExtraInvariant(Ref`S, e);
        hits := [ i : i in hits | Ref`extra[i] eq ex ];
        if #hits gt 1 then
            ex2 := NFExtraInvariant2(Ref`S, e);
            hits := [ i : i in hits | IsDefined(Ref`extra2, i) and Ref`extra2[i] eq ex2 ];
        end if;
    end if;
    if #hits ne 1 then return "?", inv; end if;
    return Ref`labels[hits[1]], inv;
end function;
