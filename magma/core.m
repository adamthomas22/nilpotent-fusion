// core.m
// Simply connected Chevalley algebra g_Z (x) F_p built from the integral
// structure constants of a Chevalley basis, the minimal module V_min reduced
// from an integral form, and conjugation invariants of nilpotent elements.
// Roots are in Bourbaki simple-root coordinates.  Basis order of the algebra:
// positive root elements, negative root elements, simple coroots h_i.

ZZ := Integers();
QQ := Rationals();

NFQFmt := recformat< name, rank, pos, roots, idx, n, QL, QB, QBinv, SC, VQ, cartan, norms >;
NFPFmt := recformat< Q, p, F, L, V, dimV >;

// ---- characteristic-free data ------------------------------------------
function NFQSetup(name)
    QL := LieAlgebra(name, QQ : Isogeny := "SC");
    x, y, h := ChevalleyBasis(QL);
    R := RootDatum(name : Isogeny := "SC");
    r := Rank(R);
    pos := [ [ZZ!c : c in Eltseq(a)] : a in PositiveRoots(R : Basis := "Root") ];
    roots := pos cat [ [-c : c in a] : a in pos ];
    E := x cat y;
    H := [ x[i]*y[i] : i in [1..r] ];
    B := E cat H;
    n := #B;
    A := Matrix(QQ, [ Eltseq(b) : b in B ]);
    assert Rank(A) eq Dimension(QL);
    Ainv := A^-1;
    C := CartanMatrix(R);            // C[i][j] = <alpha_i, alpha_j^vee>
    // the labelling of the root elements is checked, not assumed
    for i in [1..r] do
        assert pos[i] eq [ i eq j select 1 else 0 : j in [1..r] ];
        for j in [1..#roots] do
            c := &+[ roots[j][k]*C[k][i] : k in [1..r] ];
            assert H[i]*E[j] eq c*E[j];
        end for;
    end for;
    idx := AssociativeArray();
    for j in [1..#roots] do idx[roots[j]] := j; end for;
    // integral structure constants (the products are computed for i < j;
    // when the Chevalley basis is a signed permutation of the basis of QL the
    // change of coordinates is read off directly)
    mono := forall{ k : k in [1..n] | #Support(A[k]) eq 1 };
    if mono then
        col := [ Rep(Support(A[k])) : k in [1..n] ];
        inv := [ 0 : k in [1..n] ];
        for k in [1..n] do inv[col[k]] := k; end for;
    end if;
    prod := AssociativeArray();
    for i in [1..n] do for j in [i+1..n] do
        z := B[i]*B[j];
        if IsZero(z) then continue; end if;
        w := Vector(QQ, Eltseq(z));
        if mono then
            ents := [ <inv[c], w[c]/A[inv[c]][c]> : c in Support(w) ];
            Sort(~ents, func< a, b | a[1] - b[1] >);
        else
            v := w*Ainv;
            ents := [ <k, v[k]> : k in Sort(SetToSequence(Support(v))) ];
        end if;
        assert forall{ t : t in ents | Denominator(t[2]) eq 1 };
        prod[<i, j>] := [ <t[1], ZZ!t[2]> : t in ents ];
    end for; end for;
    SC := [];
    for i in [1..n] do for j in [1..n] do
        if i lt j and IsDefined(prod, <i, j>) then
            for t in prod[<i, j>] do Append(~SC, <i, j, t[1], t[2]>); end for;
        elif i gt j and IsDefined(prod, <j, i>) then
            for t in prod[<j, i>] do Append(~SC, <i, j, t[1], -t[2]>); end for;
        end if;
    end for; end for;
    if name eq "E8" then
        // the minimal module is Lie(G) itself, as a right module: row i of
        // the matrix of b_j holds the coordinates of [b_i, b_j]
        ents := [ [] : j in [1..n] ];
        for t in SC do Append(~ents[t[2]], <t[1], t[3], QQ!t[4]>); end for;
        VQ := [ Matrix(SparseMatrix(QQ, n, n, ents[j])) : j in [1..n] ];
    else
        // minimal module: integral matrices of the Chevalley basis elements
        rho := StandardRepresentation(QL);
        VQ := [ Matrix(QQ, rho(b)) : b in B ];
        d := Nrows(VQ[1]);
        for M in VQ do assert forall{ c : c in Eltseq(M) | Denominator(c) eq 1 }; end for;
        // it is a representation or an anti-representation of g_Z
        sgn := 0;
        for t in SC do
            if sgn ne 0 then break; end if;
            i := t[1]; j := t[2];
            comm := VQ[i]*VQ[j] - VQ[j]*VQ[i];
            if comm ne 0 then
                img := Matrix(QQ, rho(B[i]*B[j]));
                if comm eq img then sgn := 1; else assert comm eq -img; sgn := -1; end if;
            end if;
        end for;
        for i in [1..n] do for j in [i+1..n] do
            assert VQ[i]*VQ[j] - VQ[j]*VQ[i] eq sgn*Matrix(QQ, rho(B[i]*B[j]));
        end for; end for;
        // normalise to a right module: v.[a,b] = (v.a).b - (v.b).a
        VQ := [ sgn*M : M in VQ ];
    end if;
    // divided powers of root elements preserve the lattice (admissible lattice)
    for j in [1..#roots] do
        M := ChangeRing(VQ[j], ZZ);
        P := M; k := 1; fact := 1;
        while P ne 0 do
            assert forall{ c : c in Eltseq(P) | c mod fact eq 0 };
            k +:= 1; fact *:= k; P := P*M;
        end while;
    end for;
    norms := RootNorms(R);
    return rec< NFQFmt | name := name, rank := r, pos := pos, roots := roots, idx := idx,
        n := n, QL := QL, QB := B, QBinv := Ainv, SC := SC, VQ := VQ, cartan := C,
        norms := norms >;
end function;

// ---- reduction modulo p ---------------------------------------------------
// Field: any field of characteristic p (p = 0 allowed) instead of GF(p^Degree)
function NFPSetup(Q, p : Degree := 1, Field := 0)
    if Field cmpne 0 then F := Field; else F := GF(p^Degree); end if;
    T := [ <t[1], t[2], t[3], F!t[4]> : t in Q`SC | F!t[4] ne 0 ];
    L := LieAlgebra< F, Q`n | T : Check := false >;
    V := [ ChangeRing(M, F) : M in Q`VQ ];
    return rec< NFPFmt | Q := Q, p := p, F := F, L := L, V := V, dimV := Nrows(V[1]) >;
end function;

function NFRootIndex(Q, a)
    if Type(a) eq MonStgElt then
        s := [ StringToInteger(a[i]) : i in [1..#a] ];
    else
        s := [ ZZ!c : c in a ];
    end if;
    return Q`idx[s];
end function;

// e_a for a root a (string of digits for a positive root, or integer sequence)
function NFRoot(S, a)
    return S`L.NFRootIndex(S`Q, a);
end function;

function NFSum(S, support)
    z := S`L!0;
    for a in support do z +:= NFRoot(S, a); end for;
    return z;
end function;

// ---- invariants -----------------------------------------------------------
// Jordan block sizes of a nilpotent matrix as [<size, multiplicity>], decreasing.
function NFJordan(M)
    n := Nrows(M); rk := [n]; P := M;
    while true do
        r := Rank(P);
        assert r lt rk[#rk] or (r eq 0 and rk[#rk] eq 0);   // nilpotent
        Append(~rk, r);
        if r eq 0 then break; end if;
        P := P*M;
    end while;
    nb := [ rk[k] - rk[k+1] : k in [1..#rk-1] ] cat [0];
    return [ <k, nb[k]-nb[k+1]> : k in [#nb-1..1 by -1] | nb[k]-nb[k+1] gt 0 ];
end function;

function NFJordanString(J)
    s := "";
    for t in J do
        if #s gt 0 then s cat:= ","; end if;
        s cat:= IntegerToString(t[1]);
        if t[2] gt 1 then s cat:= "^" cat IntegerToString(t[2]); end if;
    end for;
    return s eq "" select "0" else s;
end function;

function NFAdMatrix(L, e)
    n := Dimension(L);
    return Matrix(BaseRing(L), n, n, &cat[ Eltseq(L.i*e) : i in [1..n] ]);
end function;

function NFVMatrix(S, e)
    c := Eltseq(e);
    M := ZeroMatrix(S`F, S`dimV, S`dimV);
    for i in [1..#c] do
        if c[i] ne 0 then M +:= c[i]*S`V[i]; end if;
    end for;
    return M;
end function;

// a row <label, roots, c> of NFReps applies in characteristic p:
// c = 0 always, c = p only there, c = -q everywhere except characteristic q
function NFRowApplies(row, p)
    return row[3] eq 0 or row[3] eq p or (row[3] lt 0 and -row[3] ne p);
end function;

// matrix of ad e (rows: coordinates of [b_i, e]); for E8 the module V is Lie(G)
function NFAd(S, e)
    if S`Q`name eq "E8" then return NFVMatrix(S, e); end if;
    return NFAdMatrix(S`L, e);
end function;

// nilpotent on Lie(G) and on V_min (the centre of Lie(G), when nonzero, is
// ad-nilpotent but acts on V_min by scalars)
function NFIsNilpotent(S, e)
    A := NFAd(S, e);
    return A^(S`Q`n) eq 0 and NFVMatrix(S, e)^(S`dimV) eq 0;
end function;

// dimensions of the derived series of the centraliser of e in L; A = matrix of ad e
function NFCentraliserDS(L, e : A := 0)
    if A cmpeq 0 then A := NFAdMatrix(L, e); end if;
    K := Kernel(A);
    C := sub< L | [ L!Eltseq(b) : b in Basis(K) ] >;
    assert Dimension(C) eq Dimension(K);
    ds := [ Dimension(C) ];
    D := C;
    while true do
        D2 := D*D;
        if Dimension(D2) eq Dimension(D) then break; end if;
        Append(~ds, Dimension(D2));
        D := D2;
        if Dimension(D) eq 0 then break; end if;
    end while;
    return ds;
end function;

// the full invariant used for recognition in Lie(G)
function NFInvariant(S, e)
    A := NFAd(S, e);
    JA := NFJordan(A);
    JV := S`Q`name eq "E8" select JA else NFJordan(NFVMatrix(S, e));
    return < JV, JA, NFCentraliserDS(S`L, e : A := A) >;
end function;
