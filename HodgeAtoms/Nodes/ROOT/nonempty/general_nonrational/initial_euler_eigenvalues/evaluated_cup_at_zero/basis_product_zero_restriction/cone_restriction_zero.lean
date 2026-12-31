module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_mem_grade
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep

public section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The level-`0` lift of a degree-preserving map `f` vanishes on `x` if every degree component
of `x` agrees at level `0` with that of an element of `P` killed by `f`. -/
theorem degreewiseCompletionLevelZeroLift_eq_zero_of_graded_rep
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    {S : Type} [AddCommGroup S] [Module R S] (f : P →ₗ[R] S) (hf : ∀ x ∈ J 0, f x = 0)
    (GS : ℤ → Submodule R S) (hGS : DirectSum.IsInternal GS)
    (hmaps : ∀ u : ℤ, ∀ g ∈ G u, f g ∈ GS u)
    (x : degreewiseBulkCoordinateCompletion q)
    (hx : ∀ w : ℤ, ∃ z : P, f z = 0 ∧
      (q.quotientTower w).limπ 0 (degreewiseCompletionComponent q x w) =
        (q.quotientTower w).limπ 0
          (degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q z) w)) :
    degreewiseCompletionLevelZeroLift q f hf x = 0 := by
  classical
  choose z hz0 hz using hx
  let E := (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal).symm
  let Φ : ∀ u : ℤ, G u →ₗ[R] GS u := fun u =>
    (f.domRestrict (G u)).codRestrict (GS u) (fun g => hmaps u g.1 g.2)
  have hcomm : ∀ y : ⨁ u : ℤ, G u,
      DirectSum.coeLinearMap GS (DirectSum.lmap Φ y) = f (DirectSum.coeLinearMap G y) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of u g =>
      rw [← DirectSum.lof_eq_of R, DirectSum.lmap_lof, DirectSum.lof_eq_of R,
        DirectSum.lof_eq_of R, DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have hdeg : ∀ w : ℤ, f ((E (z w) w : G w) : P) = 0 := by
    intro w
    have hcoe : DirectSum.coeLinearMap G (E (z w)) = z w :=
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal).apply_symm_apply (z w)
    have h0 : DirectSum.lmap Φ (E (z w)) = 0 := by
      apply hGS.1
      change DirectSum.coeLinearMap GS (DirectSum.lmap Φ (E (z w))) =
        DirectSum.coeLinearMap GS 0
      rw [hcomm, hcoe, hz0, map_zero]
    have h1 := congrArg (fun t : ⨁ u : ℤ, GS u => ((t w : GS w) : S)) h0
    simp only [DirectSum.lmap_apply, DirectSum.zero_apply, ZeroMemClass.coe_zero] at h1
    exact h1
  have hr : ∀ w : ℤ,
      TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) 0
          ((degreewiseCompletionComponent q x w).val 0) =
        Submodule.Quotient.mk (E (z w) w) := by
    intro w
    have hcomp : degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q (z w)) w =
        TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) (E (z w) w) := by
      rw [degreewiseCompletionComponent_eq_apply]
      change (DirectSum.lmap (fun u => TauCeti.ModuleTower.toLimQuotients (K u)
        (q.kernel_antitone u)) (E (z w))) w = _
      exact DirectSum.lmap_apply _ _ _
    have h := hz w
    rw [hcomp] at h
    have h' : (degreewiseCompletionComponent q x w).val 0 =
        (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) (E (z w) w)).val 0 :=
      (TauCeti.ModuleTower.limπ_apply _ _ _).symm.trans
        (h.trans (TauCeti.ModuleTower.limπ_apply _ _ _))
    rw [h', TauCeti.ModuleTower.coe_toLimQuotients_apply]
    exact TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ _ _ _ _
  rw [degreewiseCompletionLevelZeroLift]
  rw [degreewiseCompletionLevelLift_eq_sum_rep q x (fun w => E (z w) w) hr (le_refl 0) f hf,
    map_sum]
  exact Finset.sum_eq_zero fun w _ => hdeg w

/-- The restriction to `Q = b = 0` vanishes on an element whose degree components agree at level
`0` with those of cone-bulk tensors without constant term. -/
theorem coneBulkZeroRestriction_eq_zero_of_level_zero_rep
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (x : degreewiseBulkCoordinateCompletion data.quotData)
    (hx : ∀ w : ℤ, ∃ z, coneBulkConstantTerm R S M d z = 0 ∧
      (data.quotData.quotientTower w).limπ 0
          (degreewiseCompletionComponent data.quotData x w) =
        (data.quotData.quotientTower w).limπ 0 (degreewiseCompletionComponent data.quotData
          (degreewiseCompletionCanonicalMap data.quotData z) w)) :
    coneBulkZeroRestriction data x = 0 := by
  have hmaps : ∀ u : ℤ, ∀ y ∈ data.grading u, coneBulkConstantTerm R S M d y ∈ GS u := by
    intro u y hy
    have h := coneTensorCoefficient_mem_grade R S GS M degM wt d data u 0 (0, ∅) y hy
    have hb : (CountableSuperPolynomialAlgebra.monomialBidegree d (0, ∅)).1 = 0 := by
      simp [CountableSuperPolynomialAlgebra.monomialBidegree]
    simp only [map_zero, hb, sub_zero] at h
    exact h
  obtain ⟨hGS, _⟩ := data.grading_eq
  rw [coneBulkZeroRestriction_def]
  exact degreewiseCompletionLevelZeroLift_eq_zero_of_graded_rep data.quotData
    (coneBulkConstantTerm R S M d) (coneBulkConstantTerm_eq_zero_of_mem data 0) GS hGS hmaps x hx

/-- Transport along an equality of algebra objects is the cast of the element. -/
theorem eqToIso_algEquiv_apply {R : Type} [CommRing R] {B C : AlgCat R} (h : B = C) (y : B) :
    (eqToIso h).toAlgEquiv y = h ▸ y := by
  subst h
  rfl

/-- The restriction to `Q = b = 0` kills the filtration step `F 0` of the actual structure. -/
theorem coneBulkZeroRestriction_eq_zero_of_mem_filtration
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule R A) (𝒜 : ZMod 2 → Submodule R A)
    (F : ℕ → Ideal A) (hstruct : IsActualConeBulkStructure data e grading 𝒜 F)
    (x : A) (hx : x ∈ F 0) :
    coneBulkZeroRestriction data (e x) = 0 := by
  have h := (((isActualConeBulkStructure_iff data e grading 𝒜 F).mp hstruct).2.2 0 x).mp hx
  rw [coneBulkZeroRestriction_def]
  exact degreewiseCompletionLevelZeroLift_eq_zero_of_limπ data.quotData
    (coneBulkConstantTerm R S M d) (coneBulkConstantTerm_eq_zero_of_mem data 0) (e x) h

end HodgeAtoms
