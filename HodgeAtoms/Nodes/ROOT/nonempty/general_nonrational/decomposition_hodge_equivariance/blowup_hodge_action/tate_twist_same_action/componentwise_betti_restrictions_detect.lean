module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_pieces_span_clopen_components

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- Restrictions to the integral smooth projective open and closed subschemes detect total Betti
cohomology classes with coefficients extended to any commutative `ℚ`-algebra `A`. -/
@[blueprint "componentwise_betti_restrictions_detect"]
theorem componentwiseBettiRestrictionsDetect
    {A : Type*} [CommRing A] [Algebra ℚ A]
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom]
    (x : A ⊗[ℚ]
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))
    (hx : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
      (hO : IsOpenImmersion i.left) (hC : IsClosedImmersion i.left)
      (hI : AlgebraicGeometry.IsIntegral Y.left) (hS : Smooth Y.hom) (hP : IsProjective Y.hom),
      letI := hI
      letI := hS
      letI := hP
      ((DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange A) x = 0) :
    x = 0 := by
  classical
  obtain ⟨n, Y, j, e, hj, he, -⟩ := componentwiseBettiPiecesSpanClopenComponents X
  let V := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)
  let W (i : Fin n) := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Y i))) k : Type)
  let r (i : Fin n) : V →ₗ[ℚ] W i := DirectSum.lmap (fun k : ℕ =>
    cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (j i))))
  let f := LinearMap.pi r
  let pC := TensorProduct.piRight ℚ ℂ ℂ W
  have hc (z : ℂ ⊗[ℚ] V) : pC (f.baseChange ℂ z) = e z := by
    funext i
    rw [he]
    change pC (f.baseChange ℂ z) i = (r i).baseChange ℂ z
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [pC, f, LinearMap.baseChange_tmul, TensorProduct.piRight_apply,
        TensorProduct.piRightHom_tmul, LinearMap.pi_apply]
    | add a b ha hb =>
      rw [map_add, map_add, Pi.add_apply, ha, hb, map_add]
  have hC : Function.Injective (f.baseChange ℂ) := by
    intro a b hab
    apply e.injective
    rw [← hc, ← hc, hab]
  have hf := (LinearMap.baseChange_injective_iff ℚ V (A := ℂ) (f := f)).mp hC
  have hA : Function.Injective (f.baseChange A) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := A) f hf
  apply hA
  rw [map_zero]
  let pA := TensorProduct.piRight ℚ A A W
  apply pA.injective
  rw [map_zero]
  funext i
  obtain ⟨ho, hcl, hi, hs, hp⟩ := hj i
  have h (z : A ⊗[ℚ] V) : pA (f.baseChange A z) i = (r i).baseChange A z := by
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [pA, f, LinearMap.baseChange_tmul, TensorProduct.piRight_apply,
        TensorProduct.piRightHom_tmul, LinearMap.pi_apply]
    | add a b ha hb =>
      rw [map_add, map_add, Pi.add_apply, ha, hb, map_add]
  rw [h]
  exact hx (Y i) (j i) ho hcl hi hs hp

end HodgeAtoms.TwistInvariance
