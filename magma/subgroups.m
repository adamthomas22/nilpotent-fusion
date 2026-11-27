// subgroups.m
// Orbit representatives of Lie(X) for the simple factors of X, and fusion.
//
// A factor of X is given by its type and a map from the positive roots of
// that type (in its own Bourbaki simple-root coordinates) to the root
// elements of Lie(X) inside Lie(G).  Only the root SPACES matter: a sum of
// root elements over linearly independent roots is determined up to the
// torus of X by its support.
//
// For each factor, every linearly independent set of at most rank-many
// positive roots is taken, the sum of root elements is classified in the
// abstract algebra of that type (the "own" algebra), and its G-orbit is
// recognised in Lie(G).

NFOwnCacheQ := AssociativeArray();

function NFOwnQ(type)
    // characteristic-free data of the abstract algebra of this type
    return NFQSetup(type);
end function;

function NFIndependentSubsets(roots, maxsize)
    out := [ [] ];
    n := #roots;
    for k in [1..maxsize] do
        for T in Subsets({1..n}, k) do
            s := Sort(SetToSequence(T));
            if Rank(Matrix(ZZ, [ roots[i] : i in s ])) eq k then Append(~out, s); end if;
        end for;
    end for;
    return out;
end function;

// Root elements of a maximal-rank factor: base = roots of G (strings) forming
// a base of the subsystem, in the Bourbaki order of the factor's type.
function NFSubsystemRootMap(S, QX, base)
    r := QX`rank;
    b := [ [ StringToInteger(a[i]) : i in [1..#a] ] : a in base ];
    m := AssociativeArray();
    for g in QX`pos do
        v := [ &+[ g[i]*b[i][j] : i in [1..r] ] : j in [1..S`Q`rank] ];
        m[g] := <NFRoot(S, v), NFRoot(S, [ -c : c in v ])>;
    end for;
    return m;
end function;

// Classes of sums of root elements of one factor.
// Returns a list of records <label, own invariant, list of elements of Lie(G)>.
// exceptional = true: the own class is named from Stewart's table.
// Form = <"B" or "C", J>: in characteristic 2 Hesselink's index function on
// the natural module is added to the own invariant and to the label.
// classes of an exceptional factor from Stewart's representatives
function NFExceptionalClasses(S, QX, rootmap)
    out := [* *];
    for row in NFReps[QX`name] do
        if not NFRowApplies(row, S`p) then continue; end if;
        e := S`L!0;
        for a in row[2] do
            e +:= rootmap[[ StringToInteger(a[i]) : i in [1..#a] ]][1];
        end for;
        Append(~out, <row[1], 0, [ e ], []>);
    end for;
    return out;
end function;

// classes of a factor of type A_n: one sum of simple root elements for each partition
function NFTypeAClasses(S, QX, rootmap)
    n := QX`rank;
    out := [* *];
    for lam in Partitions(n+1) do
        if #lam eq n+1 then continue; end if;
        cuts := { &+lam[1..j] : j in [1..#lam] };
        e := S`L!0;
        for i in [1..n] do
            if i notin cuts then e +:= rootmap[[ (j eq i) select 1 else 0 : j in [1..n] ]][1]; end if;
        end for;
        J := [ <m, #[ x : x in lam | x eq m ]> : m in Reverse(Sort(SetToSequence(Set(lam)))) ];
        Append(~out, <"[" cat NFJordanString(J) cat "]", 0, [ e ], []>);
    end for;
    return out;
end function;

// MaxG > 0: keep at most MaxG elements of Lie(G) per class
function NFFactorClasses(S, QX, rootmap : Exceptional := false, Form := <>, MaxG := 0)
    p := S`p;
    SX := NFPSetup(QX, p);
    if Exceptional then RefX := NFReference(QX, p); end if;
    useChi := #Form eq 2 and p eq 2;
    subs := NFIndependentSubsets(QX`pos, QX`rank);
    owninv := [* *]; elts := [* *]; sups := [* *];
    for s in subs do
        if #s eq 0 then continue; end if;
        ex := &+[ SX`L.(QX`idx[QX`pos[i]]) : i in s ];
        inv := NFInvariant(SX, ex);
        if useChi then
            inv := < inv[1], inv[2], inv[3], NFHesselinkChi(Form[1], Form[2], NFVMatrix(SX, ex)) >;
        end if;
        eg := &+[ rootmap[QX`pos[i]][1] : i in s ];
        k := 0;
        for j in [1..#owninv] do
            if owninv[j] eq inv then k := j; break; end if;
        end for;
        if k eq 0 then
            Append(~owninv, inv); Append(~elts, [ eg ]); Append(~sups, [ s ]);
        elif MaxG eq 0 or #elts[k] lt MaxG then
            Append(~elts[k], eg); Append(~sups[k], s);
        end if;
    end for;
    // labels
    out := [* *];
    nat := [ NFJordanString(inv[1]) : inv in owninv ];
    if useChi then
        nat := [ "[" cat nat[j] cat "]{" cat NFChiString(owninv[j][4]) cat "}" : j in [1..#owninv] ];
    else
        nat := [ "[" cat s cat "]" : s in nat ];
    end if;
    for j in [1..#owninv] do
        if Exceptional then
            hits := [ i : i in [1..#RefX`labels] | RefX`invs[i] eq owninv[j] ];
            assert #hits eq 1;
            label := RefX`labels[hits[1]];
        else
            label := nat[j];
            same := [ i : i in [1..#owninv] | nat[i] eq nat[j] ];
            if #same gt 1 then
                label cat:= "#" cat IntegerToString(Index(same, j));
            end if;
        end if;
        Append(~out, <label, owninv[j], elts[j], sups[j]>);
    end for;
    return out;
end function;

// G-label of every element in a class; all must agree (reported if not).
function NFClassFusion(Ref, cls)
    labels := {};
    for e in cls[3] do
        Include(~labels, NFRecognise(Ref, e));
    end for;
    return labels;
end function;

// Fusion for X = product of factors.  factors: list of lists of classes.
// Returns rows <tuple of factor labels, G-label>.
function NFFusion(Ref, factors : Check := true)
    rows := [* *];
    S := Ref`S;
    nf := #factors;
    // consistency of each factor class on its own
    if Check then
        for f in factors do for cls in f do
            labs := NFClassFusion(Ref, cls);
            if #labs ne 1 then
                printf "  NOTE: own class %o meets several G-classes: %o\n", cls[1], labs;
            end if;
        end for; end for;
    end if;
    choices := [ [0..#f] : f in factors ];
    for c in CartesianProduct([ {@ x : x in ch @} : ch in choices ]) do
        cc := [ c[i] : i in [1..nf] ];
        if forall{ x : x in cc | x eq 0 } then continue; end if;
        e := S`L!0; lab := [];
        for i in [1..nf] do
            if cc[i] eq 0 then Append(~lab, "0");
            else
                e +:= factors[i][cc[i]][3][1];
                Append(~lab, factors[i][cc[i]][1]);
            end if;
        end for;
        g := NFRecognise(Ref, e);
        Append(~rows, <lab, g>);
    end for;
    return rows;
end function;

// Lie(T) + root spaces of the listed factors is a subalgebra of the right dimension
function NFCheckSubalgebra(S, rootmaps, torus)
    gens := torus;
    for m in rootmaps do for k in Keys(m) do
        Append(~gens, m[k][1]); Append(~gens, m[k][2]);
    end for; end for;
    V := VectorSpace(S`F, S`Q`n);
    W := sub< V | [ V!Eltseq(g) : g in gens ] >;
    for a in gens do for b in gens do
        if V!Eltseq(a*b) notin W then return false, Dimension(W); end if;
    end for; end for;
    return true, Dimension(W);
end function;
