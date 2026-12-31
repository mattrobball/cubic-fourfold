module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.cone_bulk_zero_restriction_continuous_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.degreewiseCompletionLevelLift_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.raw_derivation_canonical_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.origin_jets.raw_odd
import Mathlib.Topology.Separation.Hausdorff

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkPoly[" d "]" =>
  (MvPolynomial EvenIdx[d] ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))
local notation "Raw[" S ", " C ", " d "]" =>
  ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d])

set_option cleanup.letToHave false in
/-- On the degreewise completion of cone-bulk data over the graded Laurent scalars, the
coefficient at curve class `0` and the single odd bulk monomial `b_k` (`d k` odd) of `w`
is the zero restriction of `deriv w`, for any continuous `deriv` satisfying the product
rule relative to the zero restriction, killing the canonical images of `z`, `a`, every
curve monomial and whose value on the `l`-th canonical bulk generator is `1` if `k = l`
and `0` otherwise. Proved on the image of the raw tensor algebra by the raw odd derivation
lemma and extended by density. -/
theorem coneBulkSingletonCoefficient_eq_zeroRestriction_derivative_odd
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt_pos : ∀ q : C, q ≠ 0 → 0 < wt q)
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d)
    (k : {k : ℕ // 0 < k}) (hk : Odd (d k)) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (deriv : degreewiseBulkCoordinateCompletion data.quotData →ₗ[ℂ]
        degreewiseBulkCoordinateCompletion data.quotData),
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionTopology data.quotData) deriv →
      (∀ f g, coneBulkZeroRestriction data (deriv (f * g)) =
        coneBulkZeroRestriction data (deriv f) * coneBulkZeroRestriction data g +
        coneBulkZeroRestriction data f * coneBulkZeroRestriction data (deriv g)) →
      deriv (degreewiseCompletionCanonicalMap data.quotData
        (((LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
            (LaurentPolynomial.C Polynomial.X)) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) = 0 →
      deriv (degreewiseCompletionCanonicalMap data.quotData
        (((LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
            (LaurentPolynomial.T 1)) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) = 0 →
      (∀ c : C, deriv (degreewiseCompletionCanonicalMap data.quotData
        ((((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
          (1 : BulkPoly[d])))) = 0) →
      (∀ l : {k : ℕ // 0 < k}, deriv (degreewiseCompletionCanonicalMap data.quotData
        ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          natBulkGenerator ℂ d l))) = if k = l then 1 else 0) →
      ∀ w, coneBulkCoefficient data 0 (0, {⟨k, hk⟩}) w =
        coneBulkZeroRestriction data (deriv w) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro deriv hderivcont hderivLeib hderivz hderiva hderivQ hderivb w
  obtain ⟨E, hEcont, hEeq, -⟩ :=
    coneBulkConstantTerm_levelZeroLift_exists_continuousAlgHom data hwt_pos
  have hEr : ∀ y, E y = coneBulkZeroRestriction data y := by
    intro y
    rw [hEeq y, coneBulkZeroRestriction_def]
  have hEι : ∀ x : Raw[laur.1, C, d],
      E (degreewiseCompletionCanonicalMap data.quotData x) =
        coneBulkConstantTerm ℂ laur.1 C d x := by
    intro x
    rw [hEeq (degreewiseCompletionCanonicalMap data.quotData x)]
    exact degreewiseCompletionLevelZeroLift_canonicalMap data.quotData _ _ x
  let D : Raw[laur.1, C, d] →ₗ[ℂ] laur.1 :=
    E.toLinearMap.comp
      (deriv.comp (degreewiseCompletionCanonicalMap data.quotData).toLinearMap)
  have hD : ∀ x : Raw[laur.1, C, d], D x =
      E (deriv (degreewiseCompletionCanonicalMap data.quotData x)) := fun x => rfl
  have hzct : ∀ z : Raw[laur.1, C, d],
      coneBulkZeroRestriction data (degreewiseCompletionCanonicalMap data.quotData z) =
        coneBulkConstantTerm ℂ laur.1 C d z := by
    intro z
    rw [← hEr, hEι z]
  have hDzero : ∀ z : Raw[laur.1, C, d],
      coneBulkZeroRestriction data
        (deriv (degreewiseCompletionCanonicalMap data.quotData z)) = D z :=
    fun z => (hEr _).symm
  have hDLeib : ∀ x y : Raw[laur.1, C, d], D (x * y) =
      coneBulkConstantTerm ℂ laur.1 C d x * D y +
        D x * coneBulkConstantTerm ℂ laur.1 C d y := by
    intro x y
    have h1 : D (x * y) = E (deriv (degreewiseCompletionCanonicalMap data.quotData x *
        degreewiseCompletionCanonicalMap data.quotData y)) := by
      rw [hD, map_mul]
    rw [h1, hEr, hderivLeib, hDzero x, hDzero y, hzct x, hzct y]
    ring
  have hDz : D (((LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
        (LaurentPolynomial.C Polynomial.X)) ⊗ₜ[ℂ]
      (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d])) = 0 := by
    rw [hD, hderivz]
    exact map_zero E
  have hDa : D (((LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
        (LaurentPolynomial.T 1)) ⊗ₜ[ℂ]
      (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d])) = 0 := by
    rw [hD, hderiva]
    exact map_zero E
  have hDscalar : ∀ s : laur.1,
      D (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) = 0 :=
    rawDerivation_canonicalLaurentScalar_eq_zero degA hdegA laur D hDLeib hDz hDa
  have hDcurve : ∀ c : C,
      D ((((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
        (1 : BulkPoly[d]))) = 0 := by
    intro c
    rw [hD, hderivQ c]
    exact map_zero E
  have hDb : ∀ l : {k : ℕ // 0 < k},
      D ((((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d l)) = if k = l then (1 : laur.1) else 0 := by
    intro l
    rw [hD, hderivb l]
    split_ifs <;> simp
  have hDraw : D = coneTensorCoefficient d (0 : C) (0, {⟨k, hk⟩}) :=
    rawDerivation_oddSingletonBulkCoefficient k hk D hDLeib hDscalar hDcurve hDb
  have hcanon : ∀ {P : Type} [Ring P] [Algebra ℂ P]
      {G : ℤ → Submodule ℂ P} {K : ∀ w : ℤ, ℕ → Submodule ℂ (G w)} {J : ℕ → Ideal P}
      {alg_mem : ∀ a : ℂ, algebraMap ℂ P a ∈ G 0}
      {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
      (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
      {N : Type} [AddCommGroup N] [Module ℂ N] (f : P →ₗ[ℂ] N)
      (hf : ∀ x ∈ J n, f x = 0) (x : P),
      degreewiseCompletionLevelLift q n f hf (degreewiseCompletionCanonicalMap q x) =
        f x := by
    intro P _ _ G K J _ _ q n N _ _ f hf x
    classical
    obtain ⟨y, rfl⟩ := q.internal.2 x
    induction y using DirectSum.induction_on with
    | zero => simp
    | of w g =>
      rw [DirectSum.coeAddMonoidHom_of]
      have heG : (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal).symm
            (g : P) =
          DirectSum.lof ℂ ℤ (fun u => G u) w g := by
        rw [LinearEquiv.symm_apply_eq, DirectSum.lof_eq_of]
        change (g : P) = DirectSum.coeLinearMap G (DirectSum.of (fun u => G u) w g)
        rw [DirectSum.coeLinearMap_of]
      have h1 : degreewiseCompletionCanonicalMap q (g : P) =
          DirectSum.lof ℂ ℤ (fun u => (q.quotientTower u).lim) w
            (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) g) := by
        change DirectSum.lmap _
          ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal).symm (g : P)) =
          _
        rw [heG, DirectSum.lof_eq_of, DirectSum.lmap_of]
        rfl
      rw [h1, degreewiseCompletionLevelLift]
      erw [DirectSum.toModule_lof]
      change TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) n _ _
        (((TauCeti.ModuleTower.quotients (K w) (q.kernel_antitone w)).limπ n ∘ₗ
          TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w)) g) = _
      rw [TauCeti.ModuleTower.limπ_comp_toLimQuotients]
      exact TauCeti.ModuleTower.quotientsLift_quotientsπ _ _ _ _ _ _
    | add a b ha hb => simp only [map_add, ha, hb]
  have hcanon' : ∀ p : Raw[laur.1, C, d],
      coneBulkCoefficient data 0 (0, {⟨k, hk⟩})
          (degreewiseCompletionCanonicalMap data.quotData p) =
        coneTensorCoefficient d (0 : C) (0, {⟨k, hk⟩}) p := by
    intro p
    rw [coneBulkCoefficient_eq_levelLift]
    exact hcanon data.quotData _ _ _ p
  obtain ⟨-, hdenseι⟩ := degreewiseCompletionDenseRange data.quotData
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  letI : TopologicalSpace laur.1 := ⊥
  haveI : DiscreteTopology laur.1 := ⟨rfl⟩
  have hcontR : Continuous (fun w => coneBulkZeroRestriction data (deriv w)) := by
    have heqfun : (fun w => coneBulkZeroRestriction data (deriv w)) =
        (fun w => E (deriv w)) := funext fun w => (hEr _).symm
    rw [heqfun]
    exact hEcont.comp hderivcont
  have hcontL : Continuous (coneBulkCoefficient data 0 (0, {⟨k, hk⟩})) :=
    (degreewiseCompletionLevelLift_continuous data.quotData _ _ _).congr
      (fun x => (coneBulkCoefficient_eq_levelLift data 0 _ x).symm)
  have heqOn : Set.EqOn (coneBulkCoefficient data 0 (0, {⟨k, hk⟩}))
      (fun w => coneBulkZeroRestriction data (deriv w))
      (Set.range (degreewiseCompletionCanonicalMap data.quotData)) := by
    rintro _ ⟨p, rfl⟩
    show coneBulkCoefficient data 0 (0, {⟨k, hk⟩})
        (degreewiseCompletionCanonicalMap data.quotData p) =
      coneBulkZeroRestriction data
        (deriv (degreewiseCompletionCanonicalMap data.quotData p))
    rw [hcanon' p, ← hEr, ← hD, hDraw]
  exact congrFun (Continuous.ext_on hdenseι hcontL hcontR heqOn) w

end HodgeAtoms
