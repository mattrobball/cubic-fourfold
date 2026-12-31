module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding.api

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

/-- The unit of the bulk superpolynomial algebra has degree zero and even parity. -/
theorem one_mem_bulkHomogeneousComponent (R : Type) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ) :
    (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) ∈
      CountableSuperPolynomialAlgebra.homogeneousComponent R d (0, 0) := by
  rw [CountableSuperPolynomialAlgebra.homogeneousComponent_def]
  refine Submodule.subset_span ⟨(0, ∅), ?_, ?_⟩
  · simp [CountableSuperPolynomialAlgebra.monomialBidegree]
  · simp [Module.Basis.tensorProduct_apply, Module.Basis.ExteriorAlgebra,
      MvPolynomial.coe_basisMonomials, Algebra.TensorProduct.one_def]

/-- A homogeneous element has vanishing class at level `m` exactly when it lies in the
level ideal. -/
theorem limπ_toLimQuotients_eq_zero_iff_mem {R P : Type} [CommRing R] [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg : ∀ a : R, algebraMap R P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg mul) (u : ℤ) (m : ℕ) (y : G u) :
    (q.quotientTower u).limπ m
        (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u) y) = 0 ↔ (y : P) ∈ J m :=
  (Iff.of_eq (congrArg (· = 0) (LinearMap.congr_fun
    (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K u) (q.kernel_antitone u) m) y))).trans
      ((TauCeti.ModuleTower.quotientsπ_eq_zero_iff (K u) (q.kernel_antitone u)).trans
        (q.kernel_iff u m y))

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
  {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
  (data : ConeBulkCompletionData R S GS M degM wt d) {A : Type} [Ring A] [Algebra R A]
  (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
  (grading : ℤ × ZMod 2 → Submodule R A) (𝒜 : ZMod 2 → Submodule R A) (F : ℕ → Ideal A)
  (hG : IsActualConeBulkStructure data e grading 𝒜 F)

include hG in
/-- A curve monomial with a homogeneous scalar has the expected bidegree in the completion. -/
theorem canonicalMonomial_mem_grading (s : S) (i : ℤ) (hs : s ∈ GS i) (c : M) :
    e.symm (degreewiseCompletionCanonicalMap data.quotData
        ((s ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] 1)) ∈ grading (i + degM c, 0) := by
  have ha := coneBulkMonomial_mem_grading data s i hs c
  have hcan := degreewiseCompletionCanonicalMap_of_mem data.quotData (i + degM c) ⟨_, ha⟩
  dsimp only [Subtype.coe_mk] at hcan
  refine (hG.1 (i + degM c) 0 _).mpr ?_
  simp only [AlgEquiv.apply_symm_apply]
  refine ⟨fun u hu => ?_, fun w n => ?_⟩
  · rw [degreewiseCompletionComponent_eq_apply, hcan]
    first
      | exact DirectSum.of_eq_of_ne _ _ _ hu
      | exact DirectSum.of_eq_of_ne _ _ _ hu.symm
  · by_cases hw : w = i + degM c
    · subst hw
      refine ⟨⟨_, ha⟩, ?_, ?_⟩
      · rw [Submodule.mem_comap]
        refine Submodule.subset_span ⟨s, Submodule.mem_top, AddMonoidAlgebra.single c (1 : R),
          bulkSuperParityEquiv R d 1, Submodule.mem_map_of_mem
            (Submodule.mem_iSup_of_mem 0 (one_mem_bulkHomogeneousComponent R d)), ?_⟩
        simp
      · rw [degreewiseCompletionComponent_eq_apply, hcan]
        exact congrArg _ (DirectSum.of_eq_same _ _)
    · refine ⟨0, by simp, ?_⟩
      rw [degreewiseCompletionComponent_eq_apply, hcan]
      have h0 : ∀ y, (DirectSum.of (fun i => ↥((data.quotData.quotientTower i).lim))
          (i + degM c) y) w = 0 := fun y => by
        first
          | exact DirectSum.of_eq_of_ne _ _ _ hw
          | exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hw)
      refine (congrArg _ (h0 _)).trans ?_
      simp only [map_zero]
      exact (map_zero _).symm

include hG in
/-- A curve monomial of weight at least `m + 1` lies in the filtration step `m`. -/
theorem canonicalMonomial_mem_filtration (s : S) (i : ℤ) (hs : s ∈ GS i) (c : M) (m : ℕ)
    (hc : ((m + 1 : ℕ) : ℝ) ≤ wt c) :
    e.symm (degreewiseCompletionCanonicalMap data.quotData
        ((s ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] 1)) ∈ F m := by
  have ha := coneBulkMonomial_mem_grading data s i hs c
  have hcan := degreewiseCompletionCanonicalMap_of_mem data.quotData (i + degM c) ⟨_, ha⟩
  dsimp only [Subtype.coe_mk] at hcan
  have hJ : ((s ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
      (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) ∈ data.J m := by
    refine mem_level_of_coneTensorCoefficient_eq_zero data m _ fun q mb hq _ => ?_
    classical
    have hqc : c ≠ q := by
      rintro rfl
      exact absurd (lt_of_le_of_lt hc hq) (lt_irrefl _)
    rw [coneTensorCoefficient_tmul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right hqc, zero_smul, smul_zero]
  refine (hG.2.2 m _).mpr fun w => ?_
  simp only [AlgEquiv.apply_symm_apply]
  rw [degreewiseCompletionComponent_eq_apply, hcan]
  by_cases hw : w = i + degM c
  · subst hw
    refine (congrArg _ (DirectSum.of_eq_same _ _)).trans ?_
    exact (limπ_toLimQuotients_eq_zero_iff_mem data.quotData _ m ⟨_, ha⟩).mpr hJ
  · have h0 : ∀ y, (DirectSum.of (fun i => ↥((data.quotData.quotientTower i).lim))
        (i + degM c) y) w = 0 := fun y => by
      first
        | exact DirectSum.of_eq_of_ne _ _ _ hw
        | exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hw)
    refine (congrArg _ (h0 _)).trans ?_
    simp only [map_zero]

end HodgeAtoms.BlowupCoefficientRings
