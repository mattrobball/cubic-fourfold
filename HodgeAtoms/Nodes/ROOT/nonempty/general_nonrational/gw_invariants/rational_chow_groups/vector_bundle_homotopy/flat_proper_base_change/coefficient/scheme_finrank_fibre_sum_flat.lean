module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Flat version of `finiteFlatFinrankFibreSum`: for a finite flat morphism of
schemes, the rank at a point of the base is the sum over the points of the
scheme-theoretic fibre of the product of the local length of the fibre stalk
with the residue degree over the residue field at the base point. The flat
hypothesis is needed for invariance of the rank under base change to the
residue field; without it the formula is false (e.g. the closed immersion
`Spec (ZMod 2) ⟶ Spec ℤ` at the prime `2` has finrank `0` but fibre sum `1`).
Proof: base-change to `Spec κ(a)` and apply TauCeti's
`Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length` over the field `κ(a)`. -/
@[blueprint "finite_flat_finrank_fibre_sum_flat"]
theorem finiteFlatFinrankFibreSum_flat {C A : Scheme.{u}} (f : C ⟶ A)
    (hf : IsFinite f) (hfl : Flat f) (a : A)
    [Fintype (f.fiber a)] :
    (f.finrank a : ℚ) =
      ∑ x : f.fiber a,
        ((Module.length ((f.fiber a).presheaf.stalk x)
          ((f.fiber a).presheaf.stalk x)).toNat : ℚ) *
        ((f.fiberToSpecResidueField a).residueDegree x : ℚ) := by
  haveI : IsFinite f := hf
  haveI : Flat f := hfl
  haveI : IsFinite (f.fiberToSpecResidueField a) :=
    inferInstanceAs (IsFinite (pullback.snd f (A.fromSpecResidueField a)))
  let q : Spec (A.residueField a) := IsLocalRing.closedPoint (A.residueField a)
  have hbase :
      (f.fiberToSpecResidueField a).finrank q = f.finrank a := by
    have h := Scheme.Hom.finrank_pullback_snd f (A.fromSpecResidueField a) q
    rw [Scheme.fromSpecResidueField_apply] at h
    exact h
  have hg := Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length
    (K := ↥(A.residueField a)) (f.fiberToSpecResidueField a) q
  have hℕ : f.finrank a =
      ∑ x : f.fiber a, (f.fiberToSpecResidueField a).residueDegree x *
        (Module.length ((f.fiber a).presheaf.stalk x)
          ((f.fiber a).presheaf.stalk x)).toNat :=
    hbase.symm.trans (hg.trans (finsum_eq_sum_of_fintype _))
  rw [hℕ]
  push_cast
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

end HodgeAtoms.Stack

