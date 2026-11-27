// hesselink.m
// Hesselink's index function for nilpotent elements of sp(V) and o(V) in
// characteristic 2, computed on the natural module of the abstract algebra.
//   sp(V):  chi(m) = min{ n >= 0 : beta(e^{n+1} v, e^n v) = 0 for all v in ker e^m }
//   o(V):   chi(m) = min{ n >= 0 : Q(e^n v) = 0 for all v in ker e^m }
// It is used here as a conjugation invariant refining the Jordan type.

// primitive integral invariant bilinear form J on the natural module:
// M*J + J*Transpose(M) = 0 for the matrices M of the Chevalley basis
function NFInvariantForm(QX)
    d := Nrows(QX`VQ[1]);
    rows := [];
    for a in [1..d] do for b in [1..d] do
        E := ZeroMatrix(QQ, d, d); E[a][b] := 1;
        Append(~rows, &cat[ Eltseq(M*E + E*Transpose(M)) : M in QX`VQ ]);
    end for; end for;
    K := Nullspace(Matrix(QQ, rows));
    assert Dimension(K) eq 1;
    v := Eltseq(Basis(K)[1]);
    den := LCM([ Denominator(c) : c in v ]);
    w := [ ZZ!(c*den) : c in v ];
    g := GCD(w);
    return Matrix(ZZ, d, d, [ c div g : c in w ]);
end function;

// kind = "C": alternating form.  kind = "B": quadratic form Q with polar form J.
function NFHesselinkChi(kind, J, N)
    F := BaseRing(N); d := Nrows(N);
    J2 := ChangeRing(J, F);
    if kind eq "B" then
        assert forall{ i : i in [1..d] | IsEven(J[i][i]) };
        qd := [ F!(J[i][i] div 2) : i in [1..d] ];
        Qf := func< v | &+[ qd[i]*v[i]^2 : i in [1..d] ]
                        + &+[ F | J2[i][j]*v[i]*v[j] : j in [i+1..d], i in [1..d] ] >;
    end if;
    out := [];
    for t in NFJordan(N) do
        m := t[1];
        bas := Basis(Nullspace(N^m));
        n := 0;
        while true do
            A := N^n;
            if kind eq "C" then
                ok := forall{ b : b in bas | InnerProduct((b*A*N)*J2, b*A) eq 0 };
            else
                ok := forall{ b : b in bas | Qf(b*A) eq 0 } and
                      forall{ <b, c> : b in bas, c in bas | InnerProduct((b*A)*J2, c*A) eq 0 };
            end if;
            if ok then break; end if;
            n +:= 1;
            assert n le d;
        end while;
        Append(~out, <m, n>);
    end for;
    return out;
end function;

function NFChiString(chi)
    s := "";
    for t in chi do
        if #s gt 0 then s cat:= ","; end if;
        s cat:= IntegerToString(t[1]) cat ":" cat IntegerToString(t[2]);
    end for;
    return s;
end function;
