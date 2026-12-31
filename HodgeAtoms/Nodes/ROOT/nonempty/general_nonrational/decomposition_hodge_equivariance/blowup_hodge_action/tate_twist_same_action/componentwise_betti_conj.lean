module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open TauCeti TauCeti.Hodge
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- Lattice conjugation on the complexification of total rational Betti cohomology of a smooth
projective complex scheme exchanges the componentwise Hodge pieces `(p, q)` and `(q, p)`. -/
@[blueprint "componentwise_betti_conj"]
theorem componentwiseBettiConj (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] (pq : ℤ × ℤ) :
    (componentwiseBettiHodgePiece X pq).map
      (latticeConjugation (isBaseChange_ratTensorMap ℂ
        (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))).toEquiv.toLinearMap
      = componentwiseBettiHodgePiece X (pq.2, pq.1) := by
  classical
  have hconj : ∀ (U : Type) [AddCommGroup U] [Module ℚ U] (z : ℂ) (x : U),
      (latticeConjugation (isBaseChange_ratTensorMap ℂ U)).toEquiv (z ⊗ₜ[ℚ] x)
        = (starRingEnd ℂ z) ⊗ₜ[ℚ] x := by
    intro U _ _ z x
    have h1 : z ⊗ₜ[ℚ] x = z • ratTensorMap ℂ U x := by
      rw [ratTensorMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smulₛₗ, latticeConjugation_toEquiv_ι, ratTensorMap_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hcomm : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
      (t : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))),
      (latticeConjugation (isBaseChange_ratTensorMap ℂ
          (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)))).toEquiv
        (((DirectSum.lmap (fun k : ℕ =>
          cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ) t)
        = ((DirectSum.lmap (fun k : ℕ =>
          cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ)
          ((latticeConjugation (isBaseChange_ratTensorMap ℂ
            (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))).toEquiv t) := by
    intro Y i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul z x => simp only [LinearMap.baseChange_tmul, hconj]
  have htrans : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
      (_ : IsOpenImmersion i.left) (_ : IsClosedImmersion i.left)
      (hI : AlgebraicGeometry.IsIntegral Y.left) (hS : Smooth Y.hom) (hP : IsProjective Y.hom)
      (pq : ℤ × ℤ)
      (w : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))),
      w ∈ (canonicalRationalHodgeStructure Y).piece pq →
      (latticeConjugation (isBaseChange_ratTensorMap ℂ
          (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)))).toEquiv w
        ∈ (canonicalRationalHodgeStructure Y).piece (pq.2, pq.1) := by
    intro Y i _ _ hI hS hP pq w hw
    letI : AlgebraicGeometry.IsIntegral Y.left := hI
    letI : Smooth Y.hom := hS
    letI : IsProjective Y.hom := hP
    have hcp := (canonicalRationalHodgeStructure Y).conj_piece pq
    rw [← hcp]
    exact Submodule.mem_map_of_mem hw
  have hmem : ∀ (pq : ℤ × ℤ)
      (t : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))),
      t ∈ componentwiseBettiHodgePiece X pq →
      (latticeConjugation (isBaseChange_ratTensorMap ℂ
          (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))).toEquiv t
        ∈ componentwiseBettiHodgePiece X (pq.2, pq.1) := by
    intro pq t ht
    unfold componentwiseBettiHodgePiece at ht ⊢
    simp only [Submodule.mem_iInf] at ht ⊢
    intro Y i ho hc hI hS hP
    letI : AlgebraicGeometry.IsIntegral Y.left := hI
    letI : Smooth Y.hom := hS
    letI : IsProjective Y.hom := hP
    have h1 : ((DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ) t
        ∈ (canonicalRationalHodgeStructure Y).piece pq :=
      Submodule.mem_comap.mp (ht Y i ho hc hI hS hP)
    apply Submodule.mem_comap.mpr
    rw [← hcomm Y i t]
    exact htrans Y i ho hc hI hS hP pq _ h1
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact hmem pq x hx
  · intro y hy
    refine ⟨(latticeConjugation (isBaseChange_ratTensorMap ℂ
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))).toEquiv y,
      hmem (pq.2, pq.1) y hy, ?_⟩
    exact (latticeConjugation (isBaseChange_ratTensorMap ℂ
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))).involutive y

end HodgeAtoms.TwistInvariance
