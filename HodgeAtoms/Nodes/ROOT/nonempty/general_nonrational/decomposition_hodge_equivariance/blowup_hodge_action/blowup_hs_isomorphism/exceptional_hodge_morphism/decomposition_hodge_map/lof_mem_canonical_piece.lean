module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- A pure-degree complexified rational class lies in the canonical `(p, q)` Hodge piece
of total Betti cohomology iff it is zero, or `p, q ≥ 0`, `p + q` is its degree, and its
image under the total Betti-to-de Rham comparison lies in the degree-`k` summand copy of
`hodgePiece Y p q k`. -/
@[blueprint "lof_mem_canonical_piece"]
theorem lof_mem_canonicalRationalHodgeStructure_piece_iff
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (k : ℕ) (p q : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) :
    (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type)) k).baseChange ℂ ξ ∈
        (canonicalRationalHodgeStructure Y).piece (p, q) ↔
      ξ = 0 ∨ (0 ≤ p ∧ 0 ≤ q ∧ p.toNat + q.toNat = k ∧
        totalBettiToDeRham Y
            ((DirectSum.lof ℚ ℕ
              (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type)) k).baseChange ℂ ξ) ∈
          (hodgePiece Y p q (k : ℤ)).map
            (DirectSum.lof ℂ ℕ (fun i => DeRhamHypercohomology Y (i : ℤ)) k)) := by
  have hlofInj : ∀ η : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type),
      (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type)) k).baseChange ℂ η = 0 →
        η = 0 := by
    intro η hη
    have hid : ∀ θ : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type),
        ((DirectSum.component ℚ ℕ
          (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type)) k).baseChange ℂ)
          (((DirectSum.lof ℚ ℕ
            (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type)) k).baseChange ℂ) θ) = θ := by
      intro θ
      induction θ using TensorProduct.inductionOn with
      | tmul c x =>
        simp [LinearMap.baseChange_tmul, DirectSum.component.lof_self]
      | add θ₁ θ₂ h₁ h₂ =>
        simp [map_add, h₁, h₂]
    have h2 := hid η
    rw [hη, map_zero] at h2
    exact h2.symm
  by_cases hsign : 0 ≤ p ∧ 0 ≤ q
  · have hmkeq : (p + q).toNat = p.toNat + q.toNat := by omega
    have hpiece : (canonicalRationalHodgeStructure Y).piece (p, q) =
        ((hodgePiece Y p q (((p + q).toNat : ℕ) : ℤ)).map
          (DirectSum.lof ℂ ℕ (fun i => DeRhamHypercohomology Y (i : ℤ)) (p + q).toNat)).comap
            (totalBettiToDeRham Y) := by
      simp only [canonicalRationalHodgeStructure]
      rw [ite_eq_left hsign]
    rw [hpiece]
    constructor
    · intro hmem
      rw [Submodule.mem_comap] at hmem
      obtain ⟨w, hw, hwEq⟩ := Submodule.mem_map.mp hmem
      by_cases hmdeg : (p + q).toNat = k
      · subst hmdeg
        right
        exact ⟨hsign.1, hsign.2, by omega, ⟨w, hw, hwEq⟩⟩
      · left
        have hpt := LinearMap.congr_fun (totalBettiToDeRham_comp_lof Y k) ξ
        simp only [LinearMap.comp_apply] at hpt
        have hcomp1 : DirectSum.component ℂ ℕ (fun i => DeRhamHypercohomology Y (i : ℤ)) k
            (totalBettiToDeRham Y
              ((DirectSum.lof ℚ ℕ
                (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type)) k).baseChange ℂ ξ)) = 0 := by
          rw [← hwEq, DirectSum.component.of, dite_eq_right hmdeg]
        have htot0 : totalBettiToDeRham Y
            ((DirectSum.lof ℚ ℕ
              (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type)) k).baseChange ℂ ξ) = 0 := by
          rw [hpt] at hcomp1
          simp only [DirectSum.component.lof_self] at hcomp1
          rw [hpt, hcomp1, map_zero]
        have hlof0 : (DirectSum.lof ℚ ℕ
            (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type)) k).baseChange ℂ ξ = 0 :=
          (totalBettiToDeRham_bijective Y).injective (by rw [htot0, map_zero])
        exact hlofInj ξ hlof0
    · intro hcase
      rcases hcase with rfl | ⟨-, -, hdegk, hmem⟩
      · simp
      · rw [Submodule.mem_comap]
        have hmkeq2 : (p + q).toNat = k := by omega
        rw [hmkeq2]
        exact hmem
  · have hpiece : (canonicalRationalHodgeStructure Y).piece (p, q) = ⊥ := by
      simp only [canonicalRationalHodgeStructure]
      rw [ite_eq_right hsign]
    rw [hpiece]
    constructor
    · intro hmem
      left
      exact hlofInj ξ (by simpa using hmem)
    · intro hcase
      rcases hcase with rfl | ⟨hp0, hq0, -, -⟩
      · simp
      · exact absurd ⟨hp0, hq0⟩ hsign

end HodgeAtoms
