// elementary-divisors.m
// For the reductive maximal connected subgroups M that exist at infinitely
// many primes: the primes at which the Jordan blocks of the characteristic-0
// orbit representatives on Lie(G) and V_min differ from characteristic 0.
//
// The representatives are those of the drivers, built in characteristic 0
// (over Q, or over Q(sqrt(-7)) and Q(i) for G2 and A2 in E6): the first
// element of each class of each simple factor of M, and every tuple of them.
// For an integral nilpotent matrix N, the rank of N^k modulo p equals its rank
// over Q exactly when p does not divide the last nonzero elementary divisor
// of N^k.  The bad primes of an element are the primes dividing the last
// elementary divisor of some power of its matrix on Lie(G) or V_min (the
// matrix is first made integral; the primes dividing the denominators are
// also counted).  Over a quadratic field the matrices are taken over Z by
// restriction of scalars to a Z-basis of the maximal order; this detects
// every unramified bad prime.
//
// Also printed: the same for Stewart's representatives of the orbits of G
// (rows of NFReps valid for all large p), the characteristic-0 label of each
// representative of M (the reference with the same characteristic-0 Jordan
// blocks), the label in the tables at the largest computed prime, the bad
// primes of the representatives of the classical factors on their natural
// modules (and, for D6, a half-spin module), and the primes at which a root
// element of M is not integral or vanishes modulo p.
//
// Case from NF_ED_CASE, results directory (the .out files of the tables)
// from NF_ED_RESULTS.
SetQuitOnError(true);
SetColumns(0);
load "core.m";
load "data.m";
load "data-e8.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";
load "torus.m";
load "chevalley.m";
load "unipotent.m";
load "ufactor.m";
load "product.m";
load "integral.m";
load "fold.m";
load "dtype.m";
load "dtype8.m";
load "nonregular.m";

CASE := GetEnv("NF_ED_CASE");
RESDIR := GetEnv("NF_ED_RESULTS");
MAXALT := 6;                        // alternative elements kept per own class
BOUND := AssociativeArray(); COX := AssociativeArray();
BOUND["G2"] := 13; BOUND["F4"] := 19; BOUND["E6"] := 13; BOUND["E7"] := 19; BOUND["E8"] := 31;
COX["G2"] := 6; COX["F4"] := 12; COX["E6"] := 12; COX["E7"] := 18; COX["E8"] := 30;
TSTART := Cputime();

// ---- integral matrices and bad primes ------------------------------------------
function EDCoordData(xs, K)
    // xs: elements of K.  Returns the primes in a denominator, the primes
    // dividing every coordinate (content), and the coordinates over the
    // maximal order as rational pairs when K ne Q.
    xs := [ x : x in xs | x ne 0 ];
    if #xs eq 0 then return {}, {}; end if;
    if K cmpeq QQ then
        d := LCM([ Denominator(x) : x in xs ]);
        g := GCD([ Numerator(x*d) : x in xs ]);
        return Set(PrimeDivisors(d)), Set(PrimeDivisors(Abs(g)));
    end if;
    O := MaximalOrder(K); w := Basis(O);
    Mti := Matrix(QQ, [ Eltseq(K!b) : b in w ])^-1;
    cs := [ Vector(QQ, Eltseq(x))*Mti : x in xs ];
    d := LCM([ Denominator(c[i]) : c in cs, i in [1..2] ]);
    I := ideal< O | [ O!(d*x) : x in xs ] >;
    return Set(PrimeDivisors(d)), Set(PrimeDivisors(Norm(I)));
end function;

// integral version of a matrix over K (restriction of scalars when K ne Q)
function EDIntegral(A, K)
    if K cmpeq QQ then
        d := LCM([ Denominator(x) : x in Eltseq(A) ] cat [1]);
        return ChangeRing(d*A, ZZ), d, 1;
    end if;
    O := MaximalOrder(K); w := Basis(O);
    Mti := Matrix(QQ, [ Eltseq(K!b) : b in w ])^-1;
    n := Nrows(A); m := Ncols(A);
    ca := ZeroMatrix(QQ, n, m); cb := ZeroMatrix(QQ, n, m);
    for i in [1..n] do for j in [1..m] do
        if A[i][j] ne 0 then
            v := Vector(QQ, Eltseq(A[i][j]))*Mti;
            ca[i][j] := v[1]; cb[i][j] := v[2];
        end if;
    end for; end for;
    d := LCM([ Denominator(x) : x in Eltseq(ca) cat Eltseq(cb) ] cat [1]);
    R1 := Matrix(ZZ, RepresentationMatrix(O!w[1]));
    R2 := Matrix(ZZ, RepresentationMatrix(O!w[2]));
    B := KroneckerProduct(ChangeRing(d*ca, ZZ), R1) + KroneckerProduct(ChangeRing(d*cb, ZZ), R2);
    return B, d, 2;
end function;

function EDJordanFromRanks(rk)
    nb := [ rk[k] - rk[k+1] : k in [1..#rk-1] ] cat [0];
    return [ <k, nb[k]-nb[k+1]> : k in [#nb-1..1 by -1] | nb[k]-nb[k+1] gt 0 ];
end function;

// bad primes and characteristic-0 Jordan blocks of an integral nilpotent matrix
function EDBad(N, dv)
    bad := {}; rk := [ Nrows(N) ]; P := N; k := 0;
    while not IsZero(P) do
        ed := ElementaryDivisors(P);
        Append(~rk, #ed);
        bad join:= Set(PrimeDivisors(Abs(ed[#ed])));
        P := P*N; k +:= 1;
        assert k le Nrows(N);
    end while;
    Append(~rk, 0);
    assert forall{ r : r in rk | r mod dv eq 0 };
    return bad, EDJordanFromRanks([ r div dv : r in rk ]);
end function;

// characteristic-0 Jordan blocks only (ranks)
function EDJordan0(N, dv)
    rk := [ Nrows(N) ]; P := N; k := 0;
    while not IsZero(P) do
        Append(~rk, Rank(P)); P := P*N; k +:= 1; assert k le Nrows(N);
    end while;
    Append(~rk, 0);
    return EDJordanFromRanks([ r div dv : r in rk ]);
end function;

// data of an element e of Lie(G) over K: < bad on V, J on V, bad on Lie(G), J on Lie(G), denominator primes >
function EDElementData(SK, K, e : Full := true)
    gname := SK`Q`name;
    dp, _ := EDCoordData(Eltseq(e), K);
    out := [* *];
    mats := gname eq "E8" select [* NFVMatrix(SK, e) *] else [* NFVMatrix(SK, e), NFAdMatrix(SK`L, e) *];
    for A in mats do
        B, d, dv := EDIntegral(A, K);
        dp join:= Set(PrimeDivisors(d));
        if Full then b, J := EDBad(B, dv); else b := {}; J := EDJordan0(B, dv); end if;
        Append(~out, <b, J>);
    end for;
    if gname eq "E8" then out := [* out[1], out[1] *]; end if;
    return < out[1][1], out[1][2], out[2][1], out[2][2], dp >;
end function;

function EDSet(s)
    if #s eq 0 then return "{}"; end if;
    return "{" cat &cat[ (i gt 1 select "," else "") cat IntegerToString(x[i]) : i in [1..#x] ] cat "}"
        where x is Sort(SetToSequence(s));
end function;

function EDRootsString(R)
    return "[" cat &cat[ (i gt 1 select "," else "") cat &cat[ IntegerToString(c) : c in R[i] ] : i in [1..#R] ] cat "]";
end function;

function EDTrim(s)
    i := 1; while i le #s and s[i] eq " " do i +:= 1; end while;
    j := #s; while j ge i and s[j] eq " " do j -:= 1; end while;
    return i le j select Substring(s, i, j - i + 1) else "";
end function;

// table rows at the largest computed prime: tuple string -> G-label
function EDTable(files, gname, mname)
    best := 0; rows := AssociativeArray();
    for f in files do
        s := Read(RESDIR cat "/" cat f);
        for line in Split(s, "\n") do
            if #line lt 5 or Substring(line, 1, 4) ne "ROW " then continue; end if;
            parts := Split(line, "|");
            head := Split(parts[1], " ");
            if head[2] ne gname or head[3] ne mname then continue; end if;
            p := StringToInteger(Substring(head[4], 3, #head[4] - 2));
            if p gt best then best := p; rows := AssociativeArray(); end if;
            if p eq best then rows[EDTrim(parts[2])] := EDTrim(parts[3]); end if;
        end for;
    end for;
    return best, rows;
end function;

// ---- reference ------------------------------------------------------------------
// characteristic-0 key -> label; Full: also the bad primes (printed)
function EDReference(Q, S0 : Full := false)
    gname := Q`name; keys := AssociativeArray(); seen := [* *];
    for row in NFReps[gname] do
        if row[3] gt 0 then continue; end if;          // exists only in one characteristic
        e := NFSum(S0, row[2]);
        t0 := Cputime();
        dat := EDElementData(S0, QQ, e : Full := Full);
        key := gname eq "E8" select Sprint(dat[4]) else Sprint(<dat[2], dat[4]>);
        if IsDefined(keys, key) then
            printf "REFCLASH %o %o and %o have the same characteristic-0 Jordan blocks\n", gname, keys[key], row[1];
        end if;
        keys[key] := row[1];
        if Full then
            mb := Maximum(dat[2][1][1], dat[4][1][1]);
            printf "REF %o %o | c=%o | bad on V %o | bad on Lie(G) %o | V %o | Lie(G) %o | largest block %o | %o s\n",
                gname, row[1], row[3], EDSet(dat[1]), EDSet(dat[3]), NFJordanString(dat[2]), NFJordanString(dat[4]), mb, Cputime(t0);
        end if;
    end for;
    return keys;
end function;

// ---- characteristic-0 classes of the factors -------------------------------------
// each class: < label, own invariant, [elements of Lie(G)], [own data] >
// own data: < description, integral matrices on own modules >
function EDFactorClasses0(S, QX, rootmap)
    SX := NFPSetup(QX, 0 : Field := QQ);
    subs := NFIndependentSubsets(QX`pos, QX`rank);
    owninv := [* *]; elts := [* *]; owns := [* *];
    for s in subs do
        if #s eq 0 then continue; end if;
        ex := &+[ SX`L.(QX`idx[QX`pos[i]]) : i in s ];
        inv := NFInvariant(SX, ex);
        eg := &+[ rootmap[QX`pos[i]][1] : i in s ];
        k := 0;
        for j in [1..#owninv] do if owninv[j] eq inv then k := j; break; end if; end for;
        od := < EDRootsString([ QX`pos[i] : i in s ]), [* ChangeRing(NFVMatrix(SX, ex), ZZ) *] >;
        if k eq 0 then
            Append(~owninv, inv); Append(~elts, [ eg ]); Append(~owns, [* od *]);
        elif #elts[k] lt MAXALT then
            Append(~elts[k], eg); Append(~owns[k], od);
        end if;
    end for;
    nat := [ "[" cat NFJordanString(inv[1]) cat "]" : inv in owninv ];
    out := [* *];
    for j in [1..#owninv] do
        label := nat[j];
        same := [ i : i in [1..#owninv] | nat[i] eq nat[j] ];
        if #same gt 1 then label cat:= "#" cat IntegerToString(Index(same, j)); end if;
        Append(~out, <label, owninv[j], elts[j], owns[j]>);
    end for;
    return out;
end function;

function EDTypeDClasses0(S, QX, rootmap, HS)
    SX := NFPSetup(QX, 0 : Field := QQ);
    list := NFTypeDRootList(QX, 0);
    keys := [* *]; elts := [* *]; owns := [* *];
    for s in NFIndependentSubsets(list, QX`rank) do
        if #s eq 0 then continue; end if;
        idx := [ QX`idx[list[i]] : i in s ];
        ex := &+[ SX`L.j : j in idx ];
        hs := &+[ HS[j] : j in idx ];
        key := < NFInvariant(SX, ex), NFJordan(hs) >;
        k := 0;
        for j in [1..#keys] do if keys[j] eq key then k := j; break; end if; end for;
        if k ne 0 and #elts[k] ge MAXALT then continue; end if;
        eg := &+[ rootmap[list[i]][1] : i in s ];
        od := < EDRootsString([ list[i] : i in s ]), [* ChangeRing(NFVMatrix(SX, ex), ZZ), ChangeRing(hs, ZZ) *] >;
        if k eq 0 then Append(~keys, key); Append(~elts, [ eg ]); Append(~owns, [* od *]);
        else Append(~elts[k], eg); Append(~owns[k], od); end if;
    end for;
    nat := [ "[" cat NFJordanString(key[1][1]) cat "]" : key in keys ];
    out := [* *];
    for j in [1..#keys] do
        same := [ i : i in [1..#keys] | nat[i] eq nat[j] ];
        label := nat[j];
        if #same gt 1 then
            ord := Sort(same, func< a, b | Sprint(keys[a]) lt Sprint(keys[b]) select -1 else 1 >);
            label cat:= "#" cat IntegerToString(Index(ord, j));
        end if;
        Append(~out, <label, keys[j], elts[j], owns[j]>);
    end for;
    return out;
end function;

// D8 in odd characteristic (dtype8.m), in characteristic 0
function EDD8Classes0(S, D, rootmap)
    QX := D`QX; n := QX`rank;
    SX := NFPSetup(QX, 0 : Field := QQ);
    nat := func< R | &+[ SX`V[QX`idx[g]] : g in R ] >;
    geq := func< R | &+[ rootmap[g][1] : g in R ] >;
    t1 := D`prime1 eq n-1 select "'" else "''";
    t2 := D`prime1 eq n-1 select "''" else "'";
    veryeven := func< Jb | forall{ t : t in Jb | IsEven(t[1]) } >;
    keys := [* *]; elts := [* *]; owns := [* *];
    for mu in Partitions(n) do
        if exists{ m : m in mu | IsOdd(m) } then continue; end if;
        R := NFDLeviRoots(n, mu);
        Jb := NFJordan(nat(R));
        assert veryeven(Jb);
        R2 := [ NFDSigma(g) : g in R ];
        Append(~keys, <Jb, t1>); Append(~elts, [ geq(R) ]); Append(~owns, [* < EDRootsString(R), [* ChangeRing(nat(R), ZZ) *] > *]);
        Append(~keys, <Jb, t2>); Append(~elts, [ geq(R2) ]); Append(~owns, [* < EDRootsString(R2), [* ChangeRing(nat(R2), ZZ) *] > *]);
    end for;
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
            if k ne 0 and #elts[k] ge MAXALT then continue; end if;
            od := < EDRootsString(R), [* ChangeRing(nat(R), ZZ) *] >;
            if k eq 0 then Append(~keys, key); Append(~elts, [ geq(R) ]); Append(~owns, [* od *]);
            else Append(~elts[k], geq(R)); Append(~owns[k], od); end if;
        end for;
        if #keys eq NFTypeDCount(n) then break; end if;
    end for;
    assert #keys eq NFTypeDCount(n);
    ord := [ 1..#keys ];
    Sort(~ord, func< a, b | NFDPartitionLess(keys[a][1], keys[b][1]) ne 0 select NFDPartitionLess(keys[a][1], keys[b][1])
                           else (keys[a][2] lt keys[b][2] select -1 else 1) >);
    out := [* *];
    for j in ord do
        Append(~out, <"[" cat NFJordanString(keys[j][1]) cat "]" cat keys[j][2], keys[j], elts[j], owns[j]>);
    end for;
    return out;
end function;

// classes from the generic drivers (no own data: type A is characteristic
// free, exceptional factors use Stewart's representatives)
function EDPlain(cls)
    return [* < c[1], c[2], c[3], [* *] > : c in cls *];
end function;

// ---- the run for one subgroup ------------------------------------------------------
// factors: list of class lists; rootmaps: list of root maps of M (for the root
// element check; empty for subsystem subgroups)
procedure EDRunM(Q, SK, K, mname, factors, rootmaps, files, refkeys, bound)
    gname := Q`name; h := COX[gname];
    t0 := Cputime();
    tp, tab := EDTable(files, gname, mname);
    printf "TABLE %o %o: %o rows at p = %o (from %o)\n", gname, mname, #Keys(tab), tp, files;
    // root elements
    rbad := {};
    for m in rootmaps do
        for g in Keys(m) do for t in [1,2] do
            dp, cp := EDCoordData(Eltseq(m[g][t]), K);
            rbad join:= dp join cp;
        end for; end for;
    end for;
    printf "ROOTED %o %o | root elements not integral or vanishing at the primes %o\n", gname, mname, EDSet(rbad);
    // own data of classical factors
    obad := {};
    for i in [1..#factors] do
        for c in factors[i] do
            if #c[4] eq 0 then continue; end if;
            bb := {};
            for M in c[4][1][2] do b, _ := EDBad(M, 1); bb join:= b; end for;
            obad join:= bb;
            printf "OWNED %o %o factor %o | %o | support %o | bad primes on the own modules %o\n", gname, mname, i, c[1], c[4][1][1], EDSet(bb);
        end for;
    end for;
    // tuples
    nf := #factors;
    allbad := {}; nel := 0; nagree := 0; mism := [];
    above := AssociativeArray();
    for c in CartesianProduct([ {@ x : x in [0..#f] @} : f in factors ]) do
        cc := [ c[i] : i in [1..nf] ];
        if forall{ x : x in cc | x eq 0 } then continue; end if;
        e := SK`L!0; lab := [];
        for i in [1..nf] do
            if cc[i] eq 0 then Append(~lab, "0");
            else e +:= factors[i][cc[i]][3][1]; Append(~lab, factors[i][cc[i]][1]); end if;
        end for;
        t1 := Cputime();
        dat := EDElementData(SK, K, e);
        key := gname eq "E8" select Sprint(dat[4]) else Sprint(<dat[2], dat[4]>);
        lab0 := IsDefined(refkeys, key) select refkeys[key] else "?";
        tup := Sprintf("%o", lab);
        labt := IsDefined(tab, tup) select tab[tup] else "missing";
        ok := lab0 eq labt;
        nel +:= 1;
        if ok then nagree +:= 1; else Append(~mism, <tup, lab0, labt>); end if;
        bad := dat[1] join dat[3] join dat[5];
        allbad join:= bad;
        mb := Maximum(dat[2][1][1], dat[4][1][1]);
        hi := [ q : q in bad | q gt bound ];
        forced := [ q : q in hi | q ge h and mb gt q ];
        for q in hi do
            if not IsDefined(above, q) then above[q] := [* *]; end if;
            Append(~above[q], <tup, q in forced>);
        end for;
        printf "ED %o %o | %o | bad on V %o | bad on Lie(G) %o | denominators %o | V %o | Lie(G) %o | char 0 %o | table p=%o %o | agree %o | above %o %o, forced %o | %o s\n",
            gname, mname, tup, EDSet(dat[1]), EDSet(dat[3]), EDSet(dat[5]), NFJordanString(dat[2]), NFJordanString(dat[4]),
            lab0, tp, labt, ok, bound, EDSet(Set(hi)), EDSet(Set(forced)), Cputime(t1);
    end for;
    printf "SUMMARY %o %o | elements %o | largest bad prime %o | bad primes %o | bad primes above %o: %o | root elements %o | own %o | labels agree %o of %o, mismatches %o | %o s\n",
        gname, mname, nel, #allbad eq 0 select 0 else Maximum(allbad), EDSet(allbad), bound,
        EDSet({ q : q in allbad | q gt bound }), EDSet(rbad), EDSet(obad), nagree, nel, mism, Cputime(t0);
    for q in Sort(SetToSequence(Keys(above))) do
        printf "ABOVE %o %o p=%o | %o elements, %o forced, unforced: %o\n", gname, mname, q, #above[q],
            #[ t : t in above[q] | t[2] ], [ t[1] : t in above[q] | not t[2] ];
    end for;
end procedure;

// ---- constructions in characteristic 0 ----------------------------------------------
// root elements of X by the Chevalley relations, over Q or a quadratic field
function EDSolve(Q, QX, emb)
    S0 := NFPSetup(Q, 0 : Field := QQ);
    maps, hX, report, I := NFChevalleySolve(S0, QX, emb);
    K := QQ; SK := S0;
    if #maps eq 0 then
        P := Generic(I);
        for i in [1..Rank(P)] do
            f := UnivariatePolynomial(UnivariateEliminationIdealGenerator(I, i));
            fac := Factorisation(f);
            if exists(t){ t : t in fac | Degree(t[1]) gt 1 } then
                assert Degree(t[1]) eq 2;
                dd := Discriminant(t[1]);
                K := QuadraticField(SquarefreeFactorization(Numerator(dd)*Denominator(dd))); break;
            end if;
        end for;
        assert not (K cmpeq QQ);
        SK := NFPSetup(Q, 0 : Field := K);
        maps, hX, report := NFChevalleySolve(SK, QX, emb);
    end if;
    printf "SOLVE %o: %o solutions over %o; %o\n", QX`name, #maps, K, report;
    assert #maps ge 1;
    return K, SK, maps;
end function;

// classes of a factor as in NFClassesOfFactor (integral.m), in characteristic 0
function EDClassesOfFactor(S, X, mf)
    nm := X`name;
    if nm[1] eq "A" then return EDPlain(NFTypeAClasses(S, X, mf)); end if;
    if nm in ["G2","F4","E6","E7"] then return EDPlain(NFExceptionalClasses(S, X, mf)); end if;
    return EDFactorClasses0(S, X, mf);
end function;

procedure EDProductCase(Q, gname, mname, types, emb, files, refkeys, bound, OwnQ : Solver := 0)
    QXs := [ OwnQ[t] : t in types ];
    PQ, facs := NFProductQ(QXs);
    if Solver cmpeq 0 then
        K, SK, maps := EDSolve(Q, PQ, emb);
    else
        K := QQ; SK := NFPSetup(Q, 0 : Field := QQ);
        maps, hX, report := NFSolveRank2NR(SK, OwnQ[types[1]], emb);
        printf "SOLVE %o (torus not regular): %o solutions; %o\n", mname, #maps, report;
    end if;
    for im in [1..#maps] do
        m := maps[im];
        printf "MODEL %o %o: solution %o of %o\n", gname, mname, im, #maps;
        factors := [* EDClassesOfFactor(SK, f[1], NFFactorRootMap(m, f, PQ`rank)) : f in facs *];
        EDRunM(Q, SK, K, mname, factors, [* m *], files, refkeys, bound);
    end for;
end procedure;

// the maximal A1 (maximal-a1.m)
procedure EDMaximalA1(gname, orbit, mname, refkeys)
    Q := NFQSetup(gname);
    S0 := NFPSetup(Q, 0 : Field := QQ); L := S0`L;
    N := #Q`pos; n := Q`n; rk := Q`rank;
    C := ChangeRing(Matrix(Q`cartan), QQ);
    rr := [ r : r in NFReps[gname] | r[1] eq orbit ];
    e := NFSum(S0, rr[1][2]);
    B := Matrix(QQ, [ [ StringToInteger(a[i]) : i in [1..#a] ] : a in rr[1][2] ]);
    lamv := Solution(Transpose(B*C), Vector(QQ, [ 2 : i in [1..rk] ]));
    lam := [ ZZ!lamv[i] : i in [1..rk] ];
    h := &+[ lam[i]*L.(2*N+i) : i in [1..rk] ];
    wt := [ ZZ!(&+[ Q`roots[j][k]*C[k][i]*lam[i] : k in [1..rk], i in [1..rk] ]) : j in [1..2*N] ];
    i2 := [ j : j in [1..2*N] | wt[j] eq -2 ];
    A := Matrix(QQ, [ Eltseq(e*L.j) : j in i2 ]);
    ok, x, Kn := IsConsistent(A, Vector(QQ, Eltseq(h)));
    assert ok and Dimension(Kn) eq 0;
    f := &+[ x[i]*L.i2[i] : i in [1..#i2] ];
    assert e*f eq h and h*f eq -2*f;
    QA := NFQSetup("A1");
    PQ, facs := NFProductQ([ QA ]);
    m := AssociativeArray(); m[[1]] := < e, f >;
    factors := [* EDPlain(NFTypeAClasses(S0, QA, NFFactorRootMap(m, facs[1], 1))) *];
    EDRunM(Q, S0, QQ, mname, factors, [* m *], ["maximal-a1.out"], refkeys, 67);
end procedure;

function EDRefKeys(gname)
    Q := NFQSetup(gname); S0 := NFPSetup(Q, 0 : Field := QQ);
    return EDReference(Q, S0), Q, S0;
end function;

// ---- cases ----------------------------------------------------------------------------
printf "CASE %o\n", CASE;
if Substring(CASE, 1, 3) eq "ref" then
    gname := Split(CASE, ":")[2];
    Q := NFQSetup(gname); S0 := NFPSetup(Q, 0 : Field := QQ);
    keys := EDReference(Q, S0 : Full := true);
    printf "REFDONE %o: %o orbits with c = 0 or c < 0, characteristic-0 Jordan blocks pairwise distinct %o\n",
        gname, #Keys(keys), #Keys(keys) eq #[ r : r in NFReps[gname] | r[3] le 0 ];

elif CASE eq "G2F4:maxrank" then
    OwnQ := AssociativeArray();
    for t in ["A1","A2","B4","C3"] do OwnQ[t] := NFQSetup(t); end for;
    Xs := AssociativeArray();
    Xs["G2"] := [* <"A1.tA1", [* <"A1",["32"]>, <"A1",["10"]> *]>, <"A2", [* <"A2",["01","31"]> *]> *];
    Xs["F4"] := [* <"B4", [* <"B4",["0122","1000","0100","0010"]> *]>,
                   <"A1.C3", [* <"A1",["2342"]>, <"C3",["0001","0010","0100"]> *]>,
                   <"A2.tA2", [* <"A2",["1000","1342"]>, <"A2",["0010","0001"]> *]> *];
    for gname in ["G2","F4"] do
        refkeys, Q, S0 := EDRefKeys(gname);
        for X in Xs[gname] do
            factors := [* EDFactorClasses0(S0, OwnQ[f[1]], NFSubsystemRootMap(S0, OwnQ[f[1]], f[2])) : f in X[2] *];
            EDRunM(Q, S0, QQ, X[1], factors, [* *], ["maxrank.out"], refkeys, BOUND[gname]);
        end for;
    end for;

elif CASE eq "G2:A1" then
    refkeys := EDRefKeys("G2"); EDMaximalA1("G2", "G2", "A1", refkeys);
elif CASE eq "F4:A1" then
    refkeys := EDRefKeys("F4"); EDMaximalA1("F4", "F4", "A1", refkeys);
elif CASE eq "E7:A1a" then
    refkeys := EDRefKeys("E7"); EDMaximalA1("E7", "E7(a1)", "A1[p>=17]", refkeys);
elif CASE eq "E7:A1b" then
    refkeys := EDRefKeys("E7"); EDMaximalA1("E7", "E7", "A1[p>=19]", refkeys);
elif CASE eq "E8:A1a" then
    refkeys := EDRefKeys("E8"); EDMaximalA1("E8", "E8(a2)", "A1[p>=23]", refkeys);
elif CASE eq "E8:A1b" then
    refkeys := EDRefKeys("E8"); EDMaximalA1("E8", "E8(a1)", "A1[p>=29]", refkeys);
elif CASE eq "E8:A1c" then
    refkeys := EDRefKeys("E8"); EDMaximalA1("E8", "E8", "A1[p>=31]", refkeys);

elif CASE eq "F4:A1G2" or CASE eq "E6:A2G2" then
    OwnQ := AssociativeArray();
    for t in ["A1","A2","G2"] do OwnQ[t] := NFQSetup(t); end for;
    if CASE eq "F4:A1G2" then
        cs := <"F4", "A1.G2", ["A1","G2"], [ [[2],[0,0]], [[0],[0,1]], [[4],[1,0]] ], [ [[2],[1,0]], [[4],[0,0]] ], [2,3,1,4]>;
    else
        cs := <"E6", "A2.G2", ["A2","G2"], [ [[1,1],[0,0]], [[0,0],[0,1]], [[1,1],[1,0]] ], [ [[1,0],[1,0]], [[0,2],[0,0]] ], [4,2,3,5,1,6]>;
    end if;
    refkeys, Q, S0 := EDRefKeys(cs[1]);
    QXs := [ OwnQ[t] : t in cs[3] ];
    PQ, facs := NFProductQ(QXs);
    aW := &cat[ NFProductWeights(QXs, hw) : hw in cs[4] ];
    vW := &cat[ NFProductWeights(QXs, hw) : hw in cs[5] ];
    embs, nraw := NFTorusSearchW(Q, PQ, aW, vW, cs[6]);
    printf "TORUS %o < %o: %o embeddings\n", cs[2], cs[1], #embs;
    EDProductCase(Q, cs[1], cs[2], cs[3], embs[1], ["gaps-integral.out"], refkeys, BOUND[cs[1]], OwnQ);

elif CASE eq "E6:maxrank" then
    refkeys, Q, S0 := EDRefKeys("E6");
    OwnQ := AssociativeArray();
    for t in ["A1","A2","A5","C4","F4"] do OwnQ[t] := NFQSetup(t); end for;
    for X in [* <"A1.A5", [* <"A1", ["122321"]>, <"A5", ["100000","001000","000100","000010","000001"]> *]>,
               <"A2.A2.A2", [* <"A2", ["100000","001000"]>, <"A2", ["000010","000001"]>, <"A2", ["010000","112321"]> *]> *] do
        factors := [* EDPlain(NFTypeAClasses(S0, OwnQ[f[1]], NFSubsystemRootMap(S0, OwnQ[f[1]], f[2]))) : f in X[2] *];
        EDRunM(Q, S0, QQ, X[1], factors, [* *], ["e6-nilpotent.out"], refkeys, 13);
    end for;
    unit := func< i | [ (j eq i) select 1 else 0 : j in [1..6] ] >;
    all6 := [ unit(i) : i in [1..6] ];
    foldF4 := NFFold(Q, all6, [6,2,5,4,3,1], [1,1,1,1,1,1], [ [2], [4], [3,5], [1,6] ]);
    foldC4 := NFFold(Q, all6, [6,2,5,4,3,1], [1,-1,1,1,1,1], [ [2], [4], [3,5], [1,6] ]);
    m := NFFoldRootMap(S0, OwnQ["F4"], foldF4, [ [1,0,0,0], [0,1,0,0], [0,0,1,0], [0,0,0,1] ]);
    EDRunM(Q, S0, QQ, "F4", [* EDPlain(NFExceptionalClasses(S0, OwnQ["F4"], m)) *], [* m *], ["e6-nilpotent.out"], refkeys, 13);
    m := NFFoldRootMap(S0, OwnQ["C4"], foldC4, [ [1,1,1,0], [0,0,0,1], [0,0,1,0], [0,1,0,0] ]);
    EDRunM(Q, S0, QQ, "C4", [* EDFactorClasses0(S0, OwnQ["C4"], m) *], [* m *], ["e6-nilpotent.out"], refkeys, 13);

elif CASE eq "E6:G2" or CASE eq "E6:A2" then
    refkeys, Q, S0 := EDRefKeys("E6");
    order := [4,2,3,5,1,6];
    if CASE eq "E6:G2" then
        QX := NFQSetup("G2");
        t := NFTorusSearch(Q, QX, [ [0,1], [1,1] ], [ [2,0] ], order);
    else
        QX := NFQSetup("A2");
        t := NFTorusSearch(Q, QX, [ [1,1], [4,1], [1,4] ], [ [2,2] ], order);
    end if;
    K, SK, maps := EDSolve(Q, QX, t[1]);
    refkeysK := refkeys;
    for im in [1..#maps] do
        m := maps[im];
        printf "MODEL E6 %o: solution %o of %o over %o\n", QX`name, im, #maps, K;
        cls := QX`name eq "G2" select EDPlain(NFExceptionalClasses(SK, QX, m)) else EDPlain(NFTypeAClasses(SK, QX, m));
        EDRunM(Q, SK, K, QX`name, [* cls *], [* m *], ["e6-nilpotent.out", "e6-integral.out"], refkeysK, 13);
    end for;

elif CASE eq "E7:maxrank" then
    refkeys, Q, S0 := EDRefKeys("E7");
    OwnQ := AssociativeArray();
    for t in ["A1","A2","A5","A7","D6"] do OwnQ[t] := NFQSetup(t); end for;
    HS := NFModuleQ(OwnQ["D6"], [0,0,0,0,0,1]);
    Xs := [*
        <"A7",    [* <"A7", ["1000000","0010000","0001000","0000100","0000010","0000001","1223210"]> *]>,
        <"A2.A5", [* <"A2", ["1000000","1234321"]>, <"A5", ["0100000","0001000","0000100","0000010","0000001"]> *]>,
        <"A1.D6", [* <"A1", ["2234321"]>, <"D6", ["0000001","0000010","0000100","0001000","0100000","0010000"]> *]>
    *];
    for X in Xs do
        factors := [* *];
        for f in X[2] do
            mp := NFSubsystemRootMap(S0, OwnQ[f[1]], f[2]);
            if f[1] eq "D6" then Append(~factors, EDTypeDClasses0(S0, OwnQ["D6"], mp, HS));
            else Append(~factors, EDPlain(NFTypeAClasses(S0, OwnQ[f[1]], mp))); end if;
        end for;
        EDRunM(Q, S0, QQ, X[1], factors, [* *], ["e7-maxrank.out"], refkeys, 19);
    end for;

elif Substring(CASE, 1, 9) eq "E7:nonmax" then
    ic := StringToInteger(Split(CASE, ":")[3]);
    refkeys, Q, S0 := EDRefKeys("E7");
    OwnQ := AssociativeArray();
    for t in ["A1","A2","C3","F4","G2"] do OwnQ[t] := NFQSetup(t); end for;
    order := [4,2,3,5,1,6,7];
    cases := [*
        <"A1.F4", ["A1","F4"], [ [[2],[0,0,0,0]], [[0],[1,0,0,0]], [[2],[0,0,0,1]] ], [ [[1],[0,0,0,1]], [[3],[0,0,0,0]] ]>,
        <"G2.C3", ["G2","C3"], [ [[0,1],[0,0,0]], [[0,0],[2,0,0]], [[1,0],[0,1,0]] ], [ [[1,0],[1,0,0]], [[0,0],[0,0,1]] ]>,
        <"A1.G2", ["A1","G2"], [ [[2],[0,0]], [[0],[0,1]], [[4],[1,0]], [[2],[2,0]] ], [ [[3],[1,0]], [[1],[0,1]] ]>,
        <"A2",    ["A2"],      [ [[1,1]], [[4,4]] ], [ [[6,0]], [[0,6]] ]>,
        <"A1.A1", ["A1","A1"], [], [ [[6],[3]], [[4],[1]], [[2],[5]] ]>
    *];
    cs := cases[ic];
    QXs := [ OwnQ[t] : t in cs[2] ];
    PQ, facs := NFProductQ(QXs);
    vW := &cat[ NFProductWeights(QXs, hw) : hw in cs[4] ];
    if #cs[3] gt 0 then
        aW := &cat[ NFProductWeights(QXs, hw) : hw in cs[3] ];
        embs, nraw := NFTorusSearchW(Q, PQ, aW, vW, order);
    else
        embs := NFTorusSearchV(Q, PQ, vW);
        embs := [ e : e in embs | forall{ v : v in Q`roots | exists{ s : s in [1..2] | &+[ v[i]*e[1][i][s] : i in [1..7] ] ne 0 } } ];
    end if;
    printf "TORUS %o < E7: %o embeddings\n", cs[1], #embs;
    EDProductCase(Q, "E7", cs[1], cs[2], embs[1], ["e7-nonmaxrank.out"], refkeys, 19, OwnQ);

elif Substring(CASE, 1, 7) eq "E8:max:" then
    ic := StringToInteger(Split(CASE, ":")[3]);
    refkeys, Q, S0 := EDRefKeys("E8");
    Xs := [*
        <"A8",    [* <"A8", ["13354321","10000000","00100000","00010000","00001000","00000100","00000010","00000001"]> *]>,
        <"A4.A4", [* <"A4", ["10000000","00100000","00010000","01000000"]>, <"A4", ["23465321","00000100","00000010","00000001"]> *]>,
        <"A2.E6", [* <"A2", ["00000001","23465431"]>, <"E6", ["10000000","01000000","00100000","00010000","00001000","00000100"]> *]>,
        <"A1.E7", [* <"A1", ["23465432"]>, <"E7", ["10000000","01000000","00100000","00010000","00001000","00000100","00000010"]> *]>,
        <"D8",    [* <"D8", ["22343210","00000001","00000010","00000100","00001000","00010000","01000000","00100000"]> *]>
    *];
    X := Xs[ic];
    OwnQ := AssociativeArray();
    for f in X[2] do OwnQ[f[1]] := NFQSetup(f[1]); end for;
    factors := [* *];
    for f in X[2] do
        QX := OwnQ[f[1]];
        mp := NFSubsystemRootMap(S0, QX, f[2]);
        if f[1] eq "D8" then
            b := [ [ StringToInteger(a[k]) : k in [1..8] ] : a in f[2] ];
            cnt := [];
            for last in [7,8] do
                bs := [ b[i] : i in [1..6] ] cat [ b[last] ];
                Append(~cnt, #[ v : v in Q`roots | Rank(Matrix(QQ, bs cat [ v ])) eq 7 ]);
            end for;
            assert Sort(cnt) eq [56, 126];
            prime1 := cnt[1] eq 56 select 8 else 7;     // Lawther's marks, as in e8-maxrank.m
            DD := NFDSetup(QX, 0, NFInvariantForm(QX), prime1);
            Append(~factors, EDD8Classes0(S0, DD, mp));
        elif f[1][1] eq "E" then
            Append(~factors, EDPlain(NFExceptionalClasses(S0, QX, mp)));
        else
            Append(~factors, EDPlain(NFTypeAClasses(S0, QX, mp)));
        end if;
    end for;
    EDRunM(Q, S0, QQ, X[1], factors, [* *], ["e8-maxrank.out"], refkeys, 31);

elif CASE eq "E8:G2F4" or CASE eq "E8:B2" then
    refkeys, Q, S0 := EDRefKeys("E8");
    OwnQ := AssociativeArray();
    for t in ["G2","F4","B2"] do OwnQ[t] := NFQSetup(t); end for;
    order := [4,2,3,5,1,6,7,8];
    if CASE eq "E8:G2F4" then
        cs := <"G2.F4", ["G2","F4"], [ [[0,1],[0,0,0,0]], [[0,0],[1,0,0,0]], [[1,0],[0,0,0,1]] ]>;
    else
        cs := <"B2", ["B2"], [ [[0,2]], [[3,2]], [[0,6]] ]>;
    end if;
    QXs := [ OwnQ[t] : t in cs[2] ];
    PQ, facs := NFProductQ(QXs);
    aW := &cat[ NFProductWeights(QXs, hw) : hw in cs[3] ];
    embs, nraw := NFTorusSearchW(Q, PQ, aW, aW, order : Regular := cs[1] ne "B2");
    printf "TORUS %o < E8: %o embeddings\n", cs[1], #embs;
    if cs[1] eq "B2" then
        EDProductCase(Q, "E8", "B2", ["B2"], embs[1], ["e8-nonmaxrank.out"], refkeys, 31, OwnQ : Solver := 1);
    else
        EDProductCase(Q, "E8", "G2.F4", ["G2","F4"], embs[1], ["e8-nonmaxrank.out"], refkeys, 31, OwnQ);
    end if;

elif CASE eq "E8:A1A2" then
    refkeys, Q, S0 := EDRefKeys("E8");
    L := S0`L; N := #Q`pos; n := Q`n;
    OwnQ := AssociativeArray();
    for t in ["A1","A2"] do OwnQ[t] := NFQSetup(t); end for;
    beta := ["10000000","00100000","00010000","00001000","00000100","00000010","00000001"];
    E := [ [ L!0 : j in [1..8] ] : i in [1..8] ];
    for i in [1..7] do
        v := [ StringToInteger(beta[i][k]) : k in [1..8] ];
        E[i][i+1] := NFRoot(S0, v);
        E[i+1][i] := NFRoot(S0, [ -c : c in v ]);
    end for;
    for d in [2..7] do for i in [1..8-d] do
        j := i + d;
        E[i][j] := E[i][j-1]*E[j-1][j];
        E[j][i] := E[j][j-1]*E[j-1][i];
    end for; end for;
    H := [ E[i][i+1]*E[i+1][i] : i in [1..7] ];
    phi := function(A)
        x := L!0;
        for i in [1..8] do for j in [1..8] do
            if i ne j and A[i][j] ne 0 then x +:= A[i][j]*E[i][j]; end if;
        end for; end for;
        s := 0;
        for i in [1..7] do s +:= A[i][i]; x +:= s*H[i]; end for;
        return x;
    end function;
    QA := OwnQ["A2"];
    M := [ ZeroMatrix(QQ, 8, 8) : i in [1..8] ];
    for t in QA`SC do M[t[1]][t[3]][t[2]] := t[4]; end for;
    img := [ phi(X) : X in M ];
    Abig := HorizontalJoin([ NFAd(S0, img[i]) : i in [1,2,4,5] ]);
    C := Kernel(Abig);
    assert Dimension(C) eq 3;
    Cb := Basis(C);
    K0 := Kernel(Matrix(QQ, [ [ b[j] : j in [1..2*N] ] : b in Cb ]));
    k0 := Basis(K0)[1];
    h0 := L!Eltseq(&+[ k0[i]*Cb[i] : i in [1..3] ]);
    ev := [ Eltseq(h0*L.j)[j] : j in [1..2*N] ];
    e := L!0; f := L!0;
    for b in Cb do
        c := Eltseq(b);
        ep := L![ (j le 2*N and ev[j] gt 0) select c[j] else 0 : j in [1..n] ];
        fp := L![ (j le 2*N and ev[j] lt 0) select c[j] else 0 : j in [1..n] ];
        if ep ne 0 then e := ep; end if;
        if fp ne 0 then f := fp; end if;
    end for;
    lams := { ev[j] : j in [1..2*N] | Eltseq(e)[j] ne 0 };
    h := (2/Rep(lams))*h0;
    mu := [ Eltseq(e*f)[j]/Eltseq(h)[j] : j in [2*N+1..n] | Eltseq(h)[j] ne 0 ][1];
    f := f/mu;
    assert e*f eq h;
    PQ, facs := NFProductQ([ OwnQ["A1"], OwnQ["A2"] ]);
    m := AssociativeArray();
    m[[1,0,0]] := < e, f >;
    m[[0,1,0]] := < img[1], img[4] >;
    m[[0,0,1]] := < img[2], img[5] >;
    m[[0,1,1]] := < img[3], img[6] >;
    factors := [* EDPlain(NFTypeAClasses(S0, fc[1], NFFactorRootMap(m, fc, 3))) : fc in facs *];
    EDRunM(Q, S0, QQ, "A1.A2", factors, [* m *], ["e8-nonmaxrank.out"], refkeys, 31);
else
    error "unknown case", CASE;
end if;
printf "CASEDONE %o in %o s\n", CASE, Cputime(TSTART);
quit;
