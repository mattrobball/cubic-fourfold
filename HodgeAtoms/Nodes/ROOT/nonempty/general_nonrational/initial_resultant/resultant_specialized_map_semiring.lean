module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.resultant_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.assembly_helpers

public section

open Polynomial

namespace HodgeAtoms

/-- If monic polynomials `G` over `R1` and `F` over `R2` are mapped by ring
homomorphisms `f1 : R1 →+* S` and `f2 : R2 →+* S` into `S`, and `ev : S →+* K`
sends the resulting polynomials to `X ^ a` and `(X - C c) ^ b` with `c ≠ 0`,
then the resultant of the mapped polynomials specializes to `(-c) ^ (a * b)`
and is nonzero. The source rings only need to be semirings. -/
theorem resultant_specialized_map_semiring
    {R1 R2 S K : Type*} [Semiring R1] [Semiring R2] [CommRing S] [Field K]
    (f1 : R1 →+* S) (f2 : R2 →+* S) (ev : S →+* K)
    {G : Polynomial R1} {F : Polynomial R2} (hG : G.Monic) (hF : F.Monic)
    (a b : ℕ) (c : K) (hc : c ≠ 0)
    (hGmap : (G.map f1).map ev = Polynomial.X ^ a)
    (hFmap : (F.map f2).map ev = (Polynomial.X - Polynomial.C c) ^ b) :
    (G.map f1).map ev = Polynomial.X ^ a ∧
    (F.map f2).map ev = (Polynomial.X - Polynomial.C c) ^ b ∧
    c ≠ 0 ∧
    ev (Polynomial.resultant (G.map f1) (F.map f2)) = (-c) ^ (a * b) ∧
    Polynomial.resultant (G.map f1) (F.map f2) ≠ 0 := by
  have hGm : (G.map f1).Monic := Polynomial.Monic.map f1 hG
  have hFm : (F.map f2).Monic := Polynomial.Monic.map f2 hF
  have hGdeg : (G.map f1).natDegree = a :=
    natDegree_eq_of_map_eq_X_pow ev hGm a hGmap
  have hFdeg : (F.map f2).natDegree = b :=
    natDegree_eq_of_map_eq_X_sub_C_pow ev hFm b hFmap
  exact resultant_specialized ev (G.map f1) (F.map f2) a b c hc hGm hFm hGdeg hFdeg hGmap hFmap

end HodgeAtoms

