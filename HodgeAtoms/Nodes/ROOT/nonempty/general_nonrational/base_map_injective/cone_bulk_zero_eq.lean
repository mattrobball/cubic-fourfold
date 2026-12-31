module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneTensorCoefficient_eq_zero_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm_eq_zero_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient

public section

open scoped DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

/-- On a cone–bulk completion `S[[M, b]]`, the `(0, (0, ∅))`-coefficient linear map
`coneBulkCoefficient data 0 (0, ∅)` equals the level-`0` restriction linear map
`coneBulkZeroRestriction data`. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.cone_bulk_zero_eq"]
theorem coneBulkCoefficient_zero_eq_zeroRestriction
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) :
    coneBulkCoefficient data 0 (0, ∅) = coneBulkZeroRestriction data := by
  have hlift :
      ∀ {P : Type} [Ring P] [Algebra R P]
        {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
        {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
        {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
        (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
        {N : Type} [AddCommGroup N] [Module R N]
        (f : P →ₗ[R] N) (hf_n : ∀ x ∈ J n, f x = 0) (hf_0 : ∀ x ∈ J 0, f x = 0),
        degreewiseCompletionLevelLift q n f hf_n =
          degreewiseCompletionLevelZeroLift q f hf_0 := by
    intro P _ _ G K J alg_mem hmul q n N _ _ f hf_n hf_0
    unfold degreewiseCompletionLevelZeroLift degreewiseCompletionLevelLift
    refine DirectSum.linearMap_ext R fun w => LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
    obtain ⟨g, hg⟩ := TauCeti.ModuleTower.quotientsπ_surjective (K w) (q.kernel_antitone w) n
      ((q.quotientTower w).limπ n z)
    have h0 : TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) 0 g =
        (q.quotientTower w).limπ 0 z :=
      TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (Nat.zero_le n) hg
    change TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) n (f ∘ₗ (G w).subtype) _
        ((q.quotientTower w).limπ n z) =
      TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) 0 (f ∘ₗ (G w).subtype) _
        ((q.quotientTower w).limπ 0 z)
    rw [← hg, ← h0]
    exact (TauCeti.ModuleTower.quotientsLift_quotientsπ _ _ _ _ _ _).trans
      (TauCeti.ModuleTower.quotientsLift_quotientsπ _ _ _ _ _ _).symm
  exact hlift data.quotData
    (coneBulkCoefficientLevel wt 0 (0, ∅))
    (coneTensorCoefficient (R := R) (S := S) (M := M) d 0 (0, ∅))
    (coneTensorCoefficient_eq_zero_of_mem data 0 (0, ∅))
    (coneBulkConstantTerm_eq_zero_of_mem data 0)

end HodgeAtoms
