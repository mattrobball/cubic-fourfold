module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_pairing_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_canonical_adjoin_dense
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.curve_derivation_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_scalar_reflection

public noncomputable section

open scoped BigOperators DirectSum TensorProduct Classical Topology

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "BulkIdx[" d "]" => (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- A map between two graded completions that is contractive for all truncation levels is
continuous for the completion topologies. -/
theorem continuous_algHom_of_truncation_control
    {R : Type*} [CommRing R]
    {P1 P2 : Type*} [Ring P1] [Algebra R P1] [Ring P2] [Algebra R P2]
    {G1 : ℤ → Submodule R P1} {K1 : ∀ w, ℕ → Submodule R (G1 w)} {J1 : ℕ → Ideal P1}
    {alg1 : ∀ a : R, algebraMap R P1 a ∈ G1 0}
    {hmul1 : ∀ a b (x : G1 a) (y : G1 b), (x : P1) * (y : P1) ∈ G1 (a + b)}
    (q1 : QuotientComponentProductData G1 K1 J1 alg1 hmul1)
    {G2 : ℤ → Submodule R P2} {K2 : ∀ w, ℕ → Submodule R (G2 w)} {J2 : ℕ → Ideal P2}
    {alg2 : ∀ a : R, algebraMap R P2 a ∈ G2 0}
    {hmul2 : ∀ a b (x : G2 a) (y : G2 b), (x : P2) * (y : P2) ∈ G2 (a + b)}
    (q2 : QuotientComponentProductData G2 K2 J2 alg2 hmul2)
    (σ : degreewiseBulkCoordinateCompletion q1 →ₐ[R]
      degreewiseBulkCoordinateCompletion q2)
    (hcontrol : ∀ n : ℕ, ∃ m : ℕ,
      ∀ x : degreewiseBulkCoordinateCompletion q1,
        (∀ w : ℤ, (q1.quotientTower w).limπ m
          (degreewiseCompletionComponent q1 x w) = 0) →
        ∀ w : ℤ, (q2.quotientTower w).limπ n
          (degreewiseCompletionComponent q2 (σ x) w) = 0) :
    @Continuous _ _ (degreewiseCompletionTopology q1) (degreewiseCompletionTopology q2) σ := by
  classical
  let C1 := degreewiseBulkCoordinateCompletion q1
  let C2 := degreewiseBulkCoordinateCompletion q2
  let trunc1 (n : ℕ) (x : C1) : (w : ℤ) → (q1.quotientTower w).obj (Opposite.op n) :=
    fun w => (q1.quotientTower w).limπ n (degreewiseCompletionComponent q1 x w)
  let trunc2 (n : ℕ) (x : C2) : (w : ℤ) → (q2.quotientTower w).obj (Opposite.op n) :=
    fun w => (q2.quotientTower w).limπ n (degreewiseCompletionComponent q2 x w)
  have hnhds1 : ∀ x : C1, @nhds C1 (degreewiseCompletionTopology q1) x =
      ⨅ n : ℕ, Filter.comap (trunc1 n) (pure (trunc1 n x)) := by
    intro x
    change @nhds C1 (⨅ n : ℕ, TopologicalSpace.induced
      (fun (x : C1) (w : ℤ) =>
        (q1.quotientTower w).limπ n (degreewiseCompletionComponent q1 x w)) ⊥) x = _
    rw [nhds_iInf]
    refine iInf_congr fun n => ?_
    let : TopologicalSpace ((w : ℤ) → (q1.quotientTower w).obj (Opposite.op n)) := ⊥
    have : DiscreteTopology ((w : ℤ) → (q1.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
  have hnhds2 : ∀ x : C2, @nhds C2 (degreewiseCompletionTopology q2) x =
      ⨅ n : ℕ, Filter.comap (trunc2 n) (pure (trunc2 n x)) := by
    intro x
    change @nhds C2 (⨅ n : ℕ, TopologicalSpace.induced
      (fun (x : C2) (w : ℤ) =>
        (q2.quotientTower w).limπ n (degreewiseCompletionComponent q2 x w)) ⊥) x = _
    rw [nhds_iInf]
    refine iInf_congr fun n => ?_
    let : TopologicalSpace ((w : ℤ) → (q2.quotientTower w).obj (Opposite.op n)) := ⊥
    have : DiscreteTopology ((w : ℤ) → (q2.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
  let : TopologicalSpace C1 := degreewiseCompletionTopology q1
  let : TopologicalSpace C2 := degreewiseCompletionTopology q2
  have htrunc_sub : ∀ n (x y : C1),
      trunc1 n (x - y) = trunc1 n x - trunc1 n y := by
    intro n x y
    funext w
    change (q1.quotientTower w).limπ n
        (degreewiseCompletionComponent q1 (x - y) w) =
      (q1.quotientTower w).limπ n (degreewiseCompletionComponent q1 x w) -
        (q1.quotientTower w).limπ n (degreewiseCompletionComponent q1 y w)
    rw [degreewiseCompletionComponent_sub]
    exact map_sub ((q1.quotientTower w).limπ n) _ _
  rw [continuous_iff_continuousAt]
  intro x
  change Filter.Tendsto σ (𝓝 x) (𝓝 (σ x))
  rw [hnhds1 x, hnhds2 (σ x), Filter.tendsto_iInf]
  intro n
  obtain ⟨m, hm⟩ := hcontrol n
  rw [Filter.tendsto_comap_iff, Filter.tendsto_pure]
  filter_upwards [Filter.mem_iInf_of_mem m
    (Filter.preimage_mem_comap (m := trunc1 m) (t := {trunc1 m x}) (by simp))] with y hy
  change trunc1 m y = trunc1 m x at hy
  have hdiff : trunc1 m (y - x) = 0 := by
    rw [htrunc_sub, hy, sub_self]
  have hz : ∀ w : ℤ, (q2.quotientTower w).limπ n
      (degreewiseCompletionComponent q2 (σ (y - x)) w) = 0 := by
    apply hm (y - x)
    intro w
    exact congrFun hdiff w
  have hσy_sub : σ (y - x) = σ y - σ x := map_sub σ y x
  have hz' : trunc2 n (σ y) = trunc2 n (σ x) := by
    funext w
    have hw : (q2.quotientTower w).limπ n
        (degreewiseCompletionComponent q2 (σ y - σ x) w) = 0 := by
      rw [← hσy_sub]
      exact hz w
    have hw' : (q2.quotientTower w).limπ n
        (degreewiseCompletionComponent q2 (σ y) w) -
        (q2.quotientTower w).limπ n
          (degreewiseCompletionComponent q2 (σ x) w) = 0 := by
      rw [← map_sub]
      change (q2.quotientTower w).limπ n
        (degreewiseCompletionComponent q2 (σ y - σ x) w) = 0 at hw
      rw [← degreewiseCompletionComponent_sub]
      exact hw
    exact sub_eq_zero.mp hw'
  exact hz'

/-- Coefficient of the Laurent scalar image at a curve class and bulk monomial. -/
lemma coefficient_laurentConeBulkScalar
    {degA : ℤ} {laur : LaurentGradedCompletionData ℂ 2 degA}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (f : laur.1) (c : M) (mb : BulkIdx[d]) (p : ℕ) (k : ℤ),
      laur.presentation.coefficient p k
        (coneBulkCoefficient data c mb
          (laurentConeBulkScalar degA laur M degM wt d data f)) =
        if c = 0 ∧ mb = (0, ∅) then laur.presentation.coefficient p k f else 0 := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  classical
  intro f c mb p k
  rw [laurentConeBulkScalar_apply degA laur M degM wt d data f]
  have h := (coneBulkCoefficient_scalar_both data c mb f
    (1 : coneBulkCompletedAlgebra data)).1
  simp only [mul_one] at h
  rw [h, coneBulkCoefficient_one_eq_ite]
  by_cases hc : c = 0 ∧ mb = (0, ∅)
  · rw [if_pos hc, if_pos hc]
    simp
  · rw [if_neg hc, if_neg hc]
    simp

/-- Specialized sign-commutation for canonical cone-bulk completions, with the data equalities
and nonnegative weights made explicit. -/
theorem coneBulkMap_signs_canonical
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) du hdu)
    {M : Type} [AddCommMonoid M] {degD degE : M →+ ℤ} {wtD wtE : M →+ ℝ}
    (hwtD : ∀ c, 0 ≤ wtD c) (hwtE : ∀ c, 0 ≤ wtE c)
    {d t : Pos → ℕ}
    (Ddata : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M _ degD wtD d)
    (hD : Ddata = @coneBulkGradedCompletion ℂ _ laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      M _ degD wtD hwtD d)
    (Edata : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M _ degE wtE t)
    (hE : Edata = @coneBulkGradedCompletion ℂ _ laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      M _ degE wtE hwtE t) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (σ : coneBulkCompletedAlgebra Ddata →ₐ[ℂ] coneBulkCompletedAlgebra Edata),
      (∀ x, σ (laurentConeBulkScalar du laur M degD wtD d Ddata x) =
        laurentConeBulkScalar du laur M degE wtE t Edata x) →
      (∀ k, σ ((laurentConeBulkGenerators du laur M degD wtD d Ddata).2.2.1 k) =
        (laurentConeBulkGenerators du laur M degE wtE t Edata).2.2.1 k) →
      (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero Ddata m x →
        ConeBulkTruncationZero Edata n (σ x)) →
      (∀ (a : Pos) (c : M) (mb : BulkIdx[t]) (p : ℕ) (n : ℤ),
        laur.presentation.coefficient p n
          (coneBulkCoefficient Edata c mb
            (σ ((laurentConeBulkGenerators du laur M degD wtD d Ddata).2.2.2 a))) ≠ 0 →
          p = 0 ∧ (mb.2.card : ZMod 2) = (d a : ZMod 2)) →
      ∀ (zD pD : coneBulkCompletedAlgebra Ddata →ₗ[ℂ] coneBulkCompletedAlgebra Ddata)
        (zE pE : coneBulkCompletedAlgebra Edata →ₗ[ℂ] coneBulkCompletedAlgebra Edata),
        (∀ (x : coneBulkCompletedAlgebra Ddata) (c : M) (mb : BulkIdx[d]) (p : ℕ) (n : ℤ),
          laur.presentation.coefficient p n (coneBulkCoefficient Ddata c mb (zD x)) =
            (-1 : ℂ) ^ p * laur.presentation.coefficient p n (coneBulkCoefficient Ddata c mb x)) →
        (∀ (x : coneBulkCompletedAlgebra Ddata) (c : M) (mb : BulkIdx[d]) (p : ℕ) (n : ℤ),
          laur.presentation.coefficient p n (coneBulkCoefficient Ddata c mb (pD x)) =
            (-1 : ℂ) ^ mb.2.card *
              laur.presentation.coefficient p n (coneBulkCoefficient Ddata c mb x)) →
        (∀ (x : coneBulkCompletedAlgebra Edata) (c : M) (mb : BulkIdx[t]) (p : ℕ) (n : ℤ),
          laur.presentation.coefficient p n (coneBulkCoefficient Edata c mb (zE x)) =
            (-1 : ℂ) ^ p * laur.presentation.coefficient p n (coneBulkCoefficient Edata c mb x)) →
        (∀ (x : coneBulkCompletedAlgebra Edata) (c : M) (mb : BulkIdx[t]) (p : ℕ) (n : ℤ),
          laur.presentation.coefficient p n (coneBulkCoefficient Edata c mb (pE x)) =
            (-1 : ℂ) ^ mb.2.card *
              laur.presentation.coefficient p n (coneBulkCoefficient Edata c mb x)) →
        ∀ x, σ (zD x) = zE (σ x) ∧ σ (pD x) = pE (σ x) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  classical
  intro σ hσscal hσcurve hσcont hσbulk zD pD zE pE hzD hpD hzE hpE
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion Ddata.quotData) :=
    degreewiseCompletionTopology Ddata.quotData
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion Edata.quotData) :=
    degreewiseCompletionTopology Edata.quotData
  let opsD := canonicalLaurentConeBulkOperators du hdu laur hlaur M degD wtD hwtD d Ddata hD
  let opsE := canonicalLaurentConeBulkOperators du hdu laur hlaur M degE wtE hwtE t Edata hE
  have hSignD := coneBulkSigns_eq_canonical hdu laur hlaur degD wtD hwtD Ddata hD
  extract_lets -descend at hSignD
  obtain ⟨hzD_eq, hpD_eq, -, -, hzD_one, hpD_one, -⟩ := hSignD zD pD hzD hpD
  have hSignE := coneBulkSigns_eq_canonical hdu laur hlaur degE wtE hwtE Edata hE
  extract_lets -descend at hSignE
  obtain ⟨hzE_eq, hpE_eq, hzE_mul, hpE_mul, -, -, hPZE⟩ := hSignE zE pE hzE hpE
  have hzD_eq_ops : zD = opsD.reflect.toLinearMap := hzD_eq
  have hpD_eq_ops : pD = opsD.parity.toLinearMap := hpD_eq
  have hzE_eq_ops : zE = opsE.reflect.toLinearMap := hzE_eq
  have hpE_eq_ops : pE = opsE.parity.toLinearMap := hpE_eq
  have hσ_cont : Continuous σ := by
    refine continuous_algHom_of_truncation_control Ddata.quotData Edata.quotData σ ?_
    intro n
    obtain ⟨m, hm⟩ := hσcont n
    refine ⟨m, fun x hx => ?_⟩
    exact fun w => coneBulkTruncationZero_component Edata n (σ x)
        (hm x (coneBulkTruncationZero_of_components Ddata m x hx)) w
  have hT2 : T2Space (coneBulkCompletedAlgebra Edata) :=
    (degreewiseCompletionDenseRange Edata.quotData).1
  letI : T2Space (coneBulkCompletedAlgebra Edata) := hT2
  let sD : laur.1 → coneBulkCompletedAlgebra Ddata :=
    laurentConeBulkScalar du laur M degD wtD d Ddata
  let sE : laur.1 → coneBulkCompletedAlgebra Edata :=
    laurentConeBulkScalar du laur M degE wtE t Edata
  let zDg := (laurentConeBulkGenerators du laur M degD wtD d Ddata)
  let zEg := (laurentConeBulkGenerators du laur M degE wtE t Edata)
  have hdense : Dense (Algebra.adjoin ℂ
      (Set.range sD ∪ ({zDg.1} ∪ (Set.range zDg.2.2.1 ∪ Set.range zDg.2.2.2))) :
        Set (coneBulkCompletedAlgebra Ddata)) :=
    bulkFreeSubstitutionCanonicalAdjoinDense du laur degD wtD Ddata
  obtain ⟨reflectS, -, hreflect_coeff, -, -⟩ := laurentScalarReflection_exists du laur
  -- Scalar actions of the four sign maps.
  have hzD_scalar : ∀ f : laur.1, zD (sD f) = sD (reflectS f) := by
    intro f
    apply coneBulk_eq_of_laurentCoefficient laur Ddata
    intro c mb p n
    rw [hzD _ c mb p n, coefficient_laurentConeBulkScalar Ddata f c mb p n,
      coefficient_laurentConeBulkScalar Ddata (reflectS f) c mb p n]
    by_cases hc : c = 0 ∧ mb = (0, ∅)
    · rw [if_pos hc, if_pos hc, hreflect_coeff p n f]
    · rw [if_neg hc, if_neg hc, mul_zero]
  have hzE_scalar : ∀ f : laur.1, zE (sE f) = sE (reflectS f) := by
    intro f
    apply coneBulk_eq_of_laurentCoefficient laur Edata
    intro c mb p n
    rw [hzE _ c mb p n, coefficient_laurentConeBulkScalar Edata f c mb p n,
      coefficient_laurentConeBulkScalar Edata (reflectS f) c mb p n]
    by_cases hc : c = 0 ∧ mb = (0, ∅)
    · rw [if_pos hc, if_pos hc, hreflect_coeff p n f]
    · rw [if_neg hc, if_neg hc, mul_zero]
  have hpD_scalar : ∀ f : laur.1, pD (sD f) = sD f := by
    intro f
    apply coneBulk_eq_of_laurentCoefficient laur Ddata
    intro c mb p n
    rw [hpD _ c mb p n, coefficient_laurentConeBulkScalar Ddata f c mb p n]
    by_cases hc : c = 0 ∧ mb = (0, ∅)
    · rw [if_pos hc]
      have hcard : mb.2.card = 0 := by rw [hc.2]; rfl
      rw [hcard]; simp
    · rw [if_neg hc, mul_zero]
  have hpE_scalar : ∀ f : laur.1, pE (sE f) = sE f := by
    intro f
    apply coneBulk_eq_of_laurentCoefficient laur Edata
    intro c mb p n
    rw [hpE _ c mb p n, coefficient_laurentConeBulkScalar Edata f c mb p n]
    by_cases hc : c = 0 ∧ mb = (0, ∅)
    · rw [if_pos hc]
      have hcard : mb.2.card = 0 := by rw [hc.2]; rfl
      rw [hcard]; simp
    · rw [if_neg hc, mul_zero]
  have hopD_scalar : ∀ f : laur.1, opsD.reflect (sD f) = sD (reflectS f) := by
    intro f
    have h := hzD_scalar f
    rw [hzD_eq_ops] at h
    exact h
  have hopE_scalar : ∀ f : laur.1, opsE.reflect (sE f) = sE (reflectS f) := by
    intro f
    have h := hzE_scalar f
    rw [hzE_eq_ops] at h
    exact h
  have hopD_par_scalar : ∀ f : laur.1, opsD.parity (sD f) = sD f := by
    intro f
    have h := hpD_scalar f
    rw [hpD_eq_ops] at h
    exact h
  have hopE_par_scalar : ∀ f : laur.1, opsE.parity (sE f) = sE f := by
    intro f
    have h := hpE_scalar f
    rw [hpE_eq_ops] at h
    exact h
  -- The z generator is a scalar generator.
  let zElem : laur.1 := laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X)
  have hzD_gen : zDg.1 = sD zElem := by
    rw [(laurentConeBulkGenerators_z_a du laur M degD wtD d Ddata).1]
    exact (laurentConeBulkScalar_apply du laur M degD wtD d Ddata zElem).symm
  have hzE_gen : zEg.1 = sE zElem := by
    rw [(laurentConeBulkGenerators_z_a du laur M degE wtE t Edata).1]
    exact (laurentConeBulkScalar_apply du laur M degE wtE t Edata zElem).symm
  -- The target reflection fixes the image of each source bulk generator.
  have hzE_fix_bulk : ∀ a : Pos, opsE.reflect (σ (zDg.2.2.2 a)) =
      σ (zDg.2.2.2 a) := by
    intro a
    have hfix : zE (σ (zDg.2.2.2 a)) = σ (zDg.2.2.2 a) := by
      apply coneBulk_eq_of_laurentCoefficient laur Edata
      intro c mb p n
      rw [hzE _ c mb p n]
      by_cases hzero : laur.presentation.coefficient p n
          (coneBulkCoefficient Edata c mb (σ (zDg.2.2.2 a))) = 0
      · rw [hzero, mul_zero]
      · have hp0 := (hσbulk a c mb p n hzero).1
        rw [hp0, pow_zero, one_mul]
    rw [hzE_eq_ops] at hfix
    exact hfix
  have hzE_fix_bulk' : ∀ a : Pos, opsE.reflect (σ (zDg.2.2.2 a)) =
      σ (zDg.2.2.2 a) := hzE_fix_bulk
  have hpE_bulk : ∀ a : Pos, opsE.parity (σ (zDg.2.2.2 a)) =
      (-1 : ℂ) ^ (d a) • σ (zDg.2.2.2 a) := by
    intro a
    have hpow : ∀ {i j : ℕ}, (i : ZMod 2) = (j : ZMod 2) →
        (-1 : ℂ) ^ i = (-1 : ℂ) ^ j := by
      intro i j hij
      have hsign_mod : ∀ n : ℕ, (-1 : ℂ) ^ n = (-1 : ℂ) ^ ((n : ZMod 2).val) := by
        intro n
        rw [neg_one_pow_eq_pow_mod_two n, ZMod.val_natCast]
      calc (-1 : ℂ) ^ i = (-1 : ℂ) ^ ((i : ZMod 2).val) := hsign_mod i
        _ = (-1 : ℂ) ^ ((j : ZMod 2).val) := by rw [hij]
        _ = (-1 : ℂ) ^ j := (hsign_mod j).symm
    have hfix : pE (σ (zDg.2.2.2 a)) =
        (-1 : ℂ) ^ (d a) • σ (zDg.2.2.2 a) := by
      apply coneBulk_eq_of_laurentCoefficient laur Edata
      intro c mb p n
      rw [hpE _ c mb p n]
      simp only [map_smul, smul_eq_mul]
      by_cases hzero : laur.presentation.coefficient p n
          (coneBulkCoefficient Edata c mb (σ (zDg.2.2.2 a))) = 0
      · simp [hzero]
      · have hcard := (hσbulk a c mb p n hzero).2
        rw [hpow hcard]
    rw [hpE_eq_ops] at hfix
    exact hfix
  -- Equality of algebra maps by density.

  have hmap_z : σ.comp opsD.reflect = opsE.reflect.comp σ := by
    apply AlgHom.ext
    have hF1_cont : Continuous (σ.comp opsD.reflect) :=
      hσ_cont.comp opsD.reflect_continuous
    have hF2_cont : Continuous (opsE.reflect.comp σ) :=
      opsE.reflect_continuous.comp hσ_cont
    have hEq : Set.EqOn (σ.comp opsD.reflect) (opsE.reflect.comp σ)
        (Algebra.adjoin ℂ (Set.range sD ∪
          ({zDg.1} ∪ (Set.range zDg.2.2.1 ∪ Set.range zDg.2.2.2))) :
          Set (coneBulkCompletedAlgebra Ddata)) := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
          simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hy
          rcases hy with ⟨f, rfl⟩ | (rfl | ⟨c, rfl⟩ | ⟨k, rfl⟩)
          · change σ (opsD.reflect (sD f)) = opsE.reflect (σ (sD f))
            rw [hopD_scalar f, hσscal (reflectS f), hσscal f, hopE_scalar f]
          · change σ (opsD.reflect zDg.1) = opsE.reflect (σ zDg.1)
            have hσzgen : σ zDg.1 = zEg.1 := by
              calc σ zDg.1 = σ (sD zElem) := by rw [hzD_gen]
                _ = laurentConeBulkScalar du laur M degE wtE t Edata zElem := hσscal zElem
                _ = zEg.1 := hzE_gen.symm
            rw [opsD.reflect_z, map_neg, hσzgen, opsE.reflect_z]
          · change σ (opsD.reflect (zDg.2.2.1 c)) = opsE.reflect (σ (zDg.2.2.1 c))
            rw [opsD.reflect_Q c, hσcurve c, opsE.reflect_Q c]
          · change σ (opsD.reflect (zDg.2.2.2 k)) = opsE.reflect (σ (zDg.2.2.2 k))
            rw [opsD.reflect_b k, hzE_fix_bulk k]
      | algebraMap r => simp
      | add x y _ _ hx hy =>
          simp only [AlgHom.comp_apply, map_add, hx, hy]
      | mul x y _ _ hx hy =>
          simp only [AlgHom.comp_apply, map_mul, hx, hy]
    have hfun := Continuous.ext_on hdense hF1_cont hF2_cont hEq
    intro x
    exact congrFun hfun x
  have hmap_p : σ.comp opsD.parity = opsE.parity.comp σ := by
    apply AlgHom.ext
    have hF1_cont : Continuous (σ.comp opsD.parity) :=
      hσ_cont.comp opsD.parity_continuous
    have hF2_cont : Continuous (opsE.parity.comp σ) :=
      opsE.parity_continuous.comp hσ_cont
    have hEq : Set.EqOn (σ.comp opsD.parity) (opsE.parity.comp σ)
        (Algebra.adjoin ℂ (Set.range sD ∪
          ({zDg.1} ∪ (Set.range zDg.2.2.1 ∪ Set.range zDg.2.2.2))) :
          Set (coneBulkCompletedAlgebra Ddata)) := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
          simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hy
          rcases hy with ⟨f, rfl⟩ | (rfl | ⟨c, rfl⟩ | ⟨k, rfl⟩)
          · change σ (opsD.parity (sD f)) = opsE.parity (σ (sD f))
            rw [hopD_par_scalar f, hσscal f, hopE_par_scalar f]
          · change σ (opsD.parity zDg.1) = opsE.parity (σ zDg.1)
            have hσzgen : σ zDg.1 = zEg.1 := by
              calc σ zDg.1 = σ (sD zElem) := by rw [hzD_gen]
                _ = laurentConeBulkScalar du laur M degE wtE t Edata zElem := hσscal zElem
                _ = zEg.1 := hzE_gen.symm
            rw [opsD.parity_z, hσzgen, opsE.parity_z]
          · change σ (opsD.parity (zDg.2.2.1 c)) = opsE.parity (σ (zDg.2.2.1 c))
            rw [opsD.parity_Q c, hσcurve c, opsE.parity_Q c]
          · change σ (opsD.parity (zDg.2.2.2 k)) = opsE.parity (σ (zDg.2.2.2 k))
            rw [opsD.parity_b k, map_smul, hpE_bulk k]
      | algebraMap r => simp
      | add x y _ _ hx hy =>
          simp only [AlgHom.comp_apply, map_add, hx, hy]
      | mul x y _ _ hx hy =>
          simp only [AlgHom.comp_apply, map_mul, hx, hy]
    have hfun := Continuous.ext_on hdense hF1_cont hF2_cont hEq
    intro x
    exact congrFun hfun x
  intro x
  constructor
  · rw [hzD_eq_ops, hzE_eq_ops]
    exact congrArg (fun f : coneBulkCompletedAlgebra Ddata →ₐ[ℂ]
      coneBulkCompletedAlgebra Edata => f x) hmap_z
  · rw [hpD_eq_ops, hpE_eq_ops]
    exact congrArg (fun f : coneBulkCompletedAlgebra Ddata →ₐ[ℂ]
      coneBulkCompletedAlgebra Edata => f x) hmap_p

end HodgeAtoms
