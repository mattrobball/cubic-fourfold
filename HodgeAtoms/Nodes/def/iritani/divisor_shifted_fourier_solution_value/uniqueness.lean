module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import Mathlib.LinearAlgebra.Basis.Defs
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.fundamental_solution_normalization.numerical_rational_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.finite_ample_energy_sublevel
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Set.Card

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Left multiplication by `exp(h/z)` on integer-indexed families with values in a `ℂ`-algebra
is injective whenever `h` is nilpotent. -/
private theorem nilpotent_exp_convolution_unique
    {R : Type*} [Ring R] [Algebra ℂ R] (h : R) (hNil : IsNilpotent h)
    {ι : Type*} (mid₁ mid₂ out : ι → ℤ → R)
    (hconv₁ : ∀ i p, out i p = ∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ • h ^ k) * mid₁ i (p + (k : ℤ)))
    (hconv₂ : ∀ i p, out i p = ∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ • h ^ k) * mid₂ i (p + (k : ℤ))) :
    mid₁ = mid₂ := by
  obtain ⟨K₀, hK₀⟩ := hNil
  let K : ℕ := K₀ + 1
  have hpowK : h ^ K = 0 := by
    dsimp only [K]
    rw [pow_succ, hK₀, zero_mul]
  have hpow_ge : ∀ k : ℕ, K ≤ k → h ^ k = 0 := by
    intro k hk
    have hk' : k = K + (k - K) := by omega
    rw [hk', pow_add, hpowK, zero_mul]
  have hsum_eq : ∀ (i : ι) (p : ℤ),
      ∑ k ∈ Finset.range K,
        ((k.factorial : ℂ)⁻¹ • h ^ k) * (mid₁ i (p + (k : ℤ)) - mid₂ i (p + (k : ℤ))) = 0 := by
    intro i p
    have hsub1 : (Function.support fun k : ℕ =>
        ((k.factorial : ℂ)⁻¹ • h ^ k) * mid₁ i (p + (k : ℤ))) ⊆ (Finset.range K : Set ℕ) := by
      intro k hk
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      push Not at hge
      apply hk
      simp [hpow_ge k hge]
    have hsub2 : (Function.support fun k : ℕ =>
        ((k.factorial : ℂ)⁻¹ • h ^ k) * mid₂ i (p + (k : ℤ))) ⊆ (Finset.range K : Set ℕ) := by
      intro k hk
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      push Not at hge
      apply hk
      simp [hpow_ge k hge]
    have h1 : out i p = ∑ k ∈ Finset.range K,
        ((k.factorial : ℂ)⁻¹ • h ^ k) * mid₁ i (p + (k : ℤ)) :=
      (hconv₁ i p).trans (finsum_eq_sum_of_support_subset _ hsub1)
    have h2 : out i p = ∑ k ∈ Finset.range K,
        ((k.factorial : ℂ)⁻¹ • h ^ k) * mid₂ i (p + (k : ℤ)) :=
      (hconv₂ i p).trans (finsum_eq_sum_of_support_subset _ hsub2)
    have hdiff :
        (∑ k ∈ Finset.range K, ((k.factorial : ℂ)⁻¹ • h ^ k) * mid₁ i (p + (k : ℤ))) -
        (∑ k ∈ Finset.range K, ((k.factorial : ℂ)⁻¹ • h ^ k) * mid₂ i (p + (k : ℤ))) = 0 := by
      rw [← h1, ← h2, sub_self]
    rw [← Finset.sum_sub_distrib] at hdiff
    simpa only [mul_sub] using hdiff
  funext i p
  let δ : ℤ → R := fun q => mid₁ i q - mid₂ i q
  have hstep : ∀ d : ℕ, d ≤ K → ∀ q : ℤ, h ^ (K - d) * δ q = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ q
      simp [hpowK]
    | succ d ih =>
      intro hd q
      have hsum0 := congrArg (fun x => h ^ (K - (d + 1)) * x) (hsum_eq i q)
      rw [mul_zero, Finset.mul_sum] at hsum0
      have hKeq : K = K₀ + 1 := rfl
      rw [hKeq, Finset.sum_range_succ'] at hsum0
      have hrest :
          ∑ k ∈ Finset.range K₀,
            h ^ (K - (d + 1)) *
              (((((k + 1).factorial : ℂ)⁻¹ • h ^ (k + 1)) * δ (q + ((k + 1 : ℕ) : ℤ)))) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← pow_add]
        have hexp : K - (d + 1) + (k + 1) = k + (K - d) := by omega
        rw [hexp, pow_add, mul_assoc, ih (by omega), mul_zero, smul_zero]
      rw [hrest, zero_add] at hsum0
      dsimp only [K]
      simpa [δ] using hsum0
  have h0 := hstep K le_rfl p
  simp only [Nat.sub_self, pow_zero, one_mul, δ] at h0
  exact sub_eq_zero.mp h0

/-- `OrdinaryFundamentalSolutionInputs` uniquely determines the pairing `B` and the multilinear
correlator family `cor`, and at degree zero with unit first insertion satisfies
`cor 0 0 [1, u] = B u`. -/
@[blueprint "ordinary_fundamental_solution_inputs_unique"]
theorem ordinaryFundamentalSolutionInputs_unique_and_unit
    (Y : SmoothProjectiveComplexVariety) :
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let D := effectiveNumericalCurveClasses Y.structureMap
    (∀ (B₁ B₂ : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor₁ cor₂ : D → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B₁ cor₁ →
      OrdinaryFundamentalSolutionInputs Y B₂ cor₂ →
      B₁ = B₂ ∧ cor₁ = cor₂) ∧
    (∀ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B cor →
      ∀ u : H, cor 0 0 [1, u] = B u) := by
  let T : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let Hq := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  let HCP : ℕ → Type := fun n =>
    ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
  let HqP : ℕ → Type := fun n =>
    ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
  let change : Hq →+ H := DirectSum.map (rationalToComplexCohomology T)
  have hchange_span : Submodule.span ℂ (Set.range change) = ⊤ := by
    have hfinite := finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y.over
    have hdeg_span : ∀ n : ℕ, Submodule.span ℂ (Set.range (rationalToComplexCohomology T n)) = ⊤ := by
      intro n
      let data := rationalToComplexBettiCoefficients T
      let HQ_U : ℕ → Type := fun k => (TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
      let HC_U : ℕ → Type := fun k => (TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
      let _ : ∀ k, Module ℚ (HC_U k) := fun k => Module.compHom (HC_U k) (algebraMap ℚ ℂ)
      let jmap : HQ_U n →ₗ[ℚ] HC_U n := (data.1.2.1 n).hom
      let eQ : HQ_U n ≃ₗ[ℚ] HqP n :=
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 n).toLinearEquiv
      let eC : HC_U n ≃ₗ[ℂ] HCP n :=
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 n).toLinearEquiv
      have hι : ∀ x : HqP n, rationalToComplexCohomology T n x = eC (jmap (eQ.symm x)) := by
        intro x
        rw [rationalToComplexCohomology_apply T n x, ← (rationalToComplexBettiCoefficients T).2.2.1 n]
        rfl
      have hcomp := finiteComparison_rationalToComplexCoefficients (ComplexPoint Y.over) hfinite n
      obtain ⟨e, he⟩ := hcomp.1
      have hβ : ∀ t : TensorProduct ℚ ℂ (HQ_U n), e t = jmap.liftBaseChange ℂ t := by
        intro t
        simpa [jmap, data] using congrArg (fun f => f t) he
      have htm : ∀ t : TensorProduct ℚ ℂ (HQ_U n),
          eC (e t) ∈ Submodule.span ℂ (Set.range (rationalToComplexCohomology T n)) := by
        intro t
        rw [hβ t]
        induction t using TensorProduct.inductionOn with
        | add a b ha hb =>
          rw [map_add, map_add]
          exact Submodule.add_mem _ ha hb
        | tmul z x =>
          rw [LinearMap.liftBaseChange_tmul, map_smul]
          apply Submodule.smul_mem
          apply Submodule.subset_span
          refine ⟨eQ x, ?_⟩
          rw [hι, LinearEquiv.symm_apply_apply]
      apply Submodule.eq_top_iff'.2
      intro y
      obtain ⟨t, ht⟩ := e.surjective (eC.symm y)
      have hy : y = eC (e t) := by rw [ht, LinearEquiv.apply_symm_apply]
      rw [hy]
      exact htm t
    apply Submodule.eq_top_iff'.2
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | of n a =>
      have ha : a ∈ Submodule.span ℂ (Set.range (rationalToComplexCohomology T n)) := by
        rw [hdeg_span n]
        trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨x, rfl⟩
        apply Submodule.subset_span
        refine ⟨DirectSum.of HqP n x, ?_⟩
        exact DirectSum.map_of (rationalToComplexCohomology T) n x
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro u v _ _ hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv
      · intro z u _ hu
        rw [DirectSum.of_smul]
        exact Submodule.smul_mem _ z hu
  have hchange_one : change (1 : Hq) = (1 : H) := by
    have honeQ : (1 : Hq) = DirectSum.of HqP 0 (T.singularCohomologyZeroOne (k := ℚ)) := by
      rw [DirectSum.one_def, HodgeAtoms.singularCohomology_gOne_eq]
    have honeC : (1 : H) = DirectSum.of HCP 0 (T.singularCohomologyZeroOne (k := ℂ)) := by
      rw [DirectSum.one_def, HodgeAtoms.singularCohomology_gOne_eq]
    rw [honeQ, honeC, DirectSum.map_of, ChernPairing.changeQC_zeroOne]
  have hlin_ext : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (f g : H →ₗ[ℂ] M),
      (∀ x : Hq, f (change x) = g (change x)) → f = g := by
    intro M _ _ f g hfg
    apply LinearMap.ext
    intro y
    have hy : y ∈ Submodule.span ℂ (Set.range change) := by rw [hchange_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, rfl⟩; exact hfg x
    · simp
    · intro u v _ _ hu hv; simp [hu, hv]
    · intro z u _ hu; simp [hu]
  have hml_ext : ∀ {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
      (f g : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => H) M),
      (∀ xs : Fin n → Hq, f (fun i => change (xs i)) = g (fun i => change (xs i))) → f = g := by
    intro n
    induction n with
    | zero =>
      intro M _ _ f g hfg
      apply MultilinearMap.ext
      intro v
      have hv : v = fun i => change (Fin.elim0 i) := by funext i; exact Fin.elim0 i
      rw [hv]
      exact hfg Fin.elim0
    | succ n ih =>
      intro M _ _ f g hfg
      have hcurr : f.curryLeft = g.curryLeft := by
        apply hlin_ext
        intro x
        apply ih
        intro xs
        let xcons : Fin (n + 1) → Hq := Fin.cons x xs
        have hcons : Fin.cons (change x) (fun i => change (xs i)) =
            fun i => change (xcons i) := by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [xcons]
        change f (Fin.cons (change x) (fun i => change (xs i))) =
          g (Fin.cons (change x) (fun i => change (xs i)))
        rw [hcons]
        exact hfg xcons
      apply MultilinearMap.ext
      intro v
      have hv := congrArg (fun L => L (v 0) (Fin.tail v)) hcurr
      simpa only [MultilinearMap.curryLeft_apply, Fin.cons_self_tail] using hv
  refine ⟨?_, ?_⟩
  · intro B₁ B₂ cor₁ cor₂ hIn₁ hIn₂
    refine ⟨?_, ?_⟩
    · apply LinearEquiv.toLinearMap_injective
      apply hlin_ext
      intro x
      apply hlin_ext
      intro y
      exact (hIn₁.1 x y).trans (hIn₂.1 x y).symm
    · funext d k l
      obtain ⟨M₁, hM₁⟩ := hIn₁.2.1 d k l.length
      obtain ⟨M₂, hM₂⟩ := hIn₂.2.1 d k l.length
      have hM_eq : M₁ = M₂ := by
        apply hml_ext
        intro xs
        apply hlin_ext
        intro bq
        have h1 : M₁ (fun i => change (xs i)) (change bq) =
            cor₁ d k ((List.ofFn xs).map change) (change bq) := by
          rw [hM₁, List.map_ofFn]
          rfl
        have h2 : M₂ (fun i => change (xs i)) (change bq) =
            cor₂ d k ((List.ofFn xs).map change) (change bq) := by
          rw [hM₂, List.map_ofFn]
          rfl
        exact (h1.trans ((hIn₁.2.2 d k (List.ofFn xs) bq).trans
          (hIn₂.2.2 d k (List.ofFn xs) bq).symm)).trans h2.symm
      have hl : l = List.ofFn l.get := (List.ofFn_get l).symm
      rw [hl, ← hM₁ l.get, ← hM₂ l.get, hM_eq]
  · intro B cor hIn
    obtain ⟨M2, hM2⟩ := hIn.2.1 0 0 2
    have hM2_pair : ∀ x y : H, M2 ![x, y] = cor 0 0 [x, y] := by
      intro x y
      rw [hM2]
      rfl
    let L1 : H →ₗ[ℂ] Module.Dual ℂ H :=
      { toFun := fun u => M2 ![1, u]
        map_add' := fun u₁ u₂ => by
          have hupd : (![1, u₁ + u₂] : Fin 2 → H) = Function.update ![1, u₁] 1 (u₁ + u₂) := by
            funext i; fin_cases i <;> rfl
          have hupd1 : (![1, u₁] : Fin 2 → H) = Function.update ![1, u₁] 1 u₁ := by
            funext i; fin_cases i <;> rfl
          have hupd2 : (![1, u₂] : Fin 2 → H) = Function.update ![1, u₁] 1 u₂ := by
            funext i; fin_cases i <;> rfl
          rw [hupd, M2.map_update_add, ← hupd1, ← hupd2]
        map_smul' := fun r u => by
          have hupd : (![1, r • u] : Fin 2 → H) = Function.update ![1, u] 1 (r • u) := by
            funext i; fin_cases i <;> rfl
          have hupd1 : (![1, u] : Fin 2 → H) = Function.update ![1, u] 1 u := by
            funext i; fin_cases i <;> rfl
          rw [hupd, M2.map_update_smul, ← hupd1] }
    have hL1_eq : L1 = B.toLinearMap := by
      apply hlin_ext
      intro x
      apply hlin_ext
      intro y
      change M2 ![1, change x] (change y) = B (change x) (change y)
      rw [hM2_pair, ← hchange_one]
      have hlist : [change (1 : Hq), change x] = ([1, x] : List Hq).map change := rfl
      have hcor12 := hIn.2.2 0 0 [1, x] y
      dsimp only at hcor12
      rw [hlist, hcor12, hIn.1 x y]
      have hmarks : ([1, x] ++ [y] : List Hq).get = ![(1 : Hq), x, y] := by
        funext i; fin_cases i <;> rfl
      have hcup := fundamentalSolutionNormalization_numericalRationalCup Y 1
      dsimp only at hcup
      have hcup_pow : (fun i : Fin 3 => if i = Fin.last 2 then (0 : ℕ) else 0) = fun _ => 0 := by
        funext i; simp
      have h1xy := hcup 0 ![x] (1 : Hq) y
      have hxy1 := hcup 0 ![y] x (1 : Hq)
      rw [hcup_pow] at h1xy hxy1
      have hcons1 : Fin.cons (1 : Hq) (Fin.snoc ![x] y) = ![1, x, y] := by
        funext i; fin_cases i <;> rfl
      have hcons2 : Fin.cons x (Fin.snoc ![y] (1 : Hq)) = ![x, y, 1] := by
        funext i; fin_cases i <;> rfl
      rw [hcons1] at h1xy
      rw [hcons2] at hxy1
      have hof1 : (List.ofFn ![x]).prod = x := by simp
      have hof2 : (List.ofFn ![y]).prod = y := by simp
      rw [hof1, one_mul, ite_eq_left rfl] at h1xy
      rw [hof2, ite_eq_left rfl] at hxy1
      have hrat : (descendantCorrelators Y 3 (fun _ => 0)).2 0 ![(1 : Hq), x, y] =
          (descendantCorrelators Y 3 (fun _ => 0)).2 0 ![x, y, (1 : Hq)] := by
        rw [h1xy, hxy1]
        simp [mul_one]
      have hpow0' : (fun i : Fin (([1, x] ++ [y] : List Hq)).length =>
          if i.val = ([1, x] : List Hq).length then (0 : ℕ) else 0) = fun _ => 0 := by
        funext i; simp
      rw [hpow0']
      change (((descendantCorrelators Y 3 (fun _ => 0)).2 0
        (([1, x] ++ [y] : List Hq).get) : ℚ) : ℂ) = _
      rw [hmarks, hrat]
    intro u
    rw [← hM2_pair 1 u]
    exact congrArg (fun f => f u) hL1_eq

/-- The pairing `B` and the multilinear correlator family `cor` are uniquely determined by
`OrdinaryFundamentalSolutionInputs`. -/
theorem ordinaryFundamentalSolutionInputs_unique
    (Y : SmoothProjectiveComplexVariety) :
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let D := effectiveNumericalCurveClasses Y.structureMap
    ∀ (B₁ B₂ : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor₁ cor₂ : D → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B₁ cor₁ →
      OrdinaryFundamentalSolutionInputs Y B₂ cor₂ →
      B₁ = B₂ ∧ cor₁ = cor₂ :=
  (ordinaryFundamentalSolutionInputs_unique_and_unit Y).1

/-- Every smooth projective complex variety carries an additive real energy `E` on effective
numerical curve classes that is strictly positive on nonzero classes, together with a
natural-number rank function strictly monotone in `E`. -/
private theorem ample_energy_rank_exists (Y : SmoothProjectiveComplexVariety) :
    let D := effectiveNumericalCurveClasses Y.structureMap
    ∃ (E : D →+ ℝ) (rankE : D → ℕ),
      (∀ d : D, d ≠ 0 → 0 < E d) ∧
      (∀ d : D, 0 ≤ E d) ∧
      (∀ {d₁ d₂ : D}, E d₁ < E d₂ → rankE d₁ < rankE d₂) ∧
      (∀ {d₁ d₂ : D}, E d₁ = E d₂ → rankE d₁ = rankE d₂) := by
  let D := effectiveNumericalCurveClasses Y.structureMap
  have hGroth : IsGrothendieckProjective Y.structureMap :=
    smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let _ : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  let _ : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) := hGroth
  obtain ⟨Lample, hLample⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  let E : D →+ ℝ := energyOnEffectiveNumericalClasses Y.structureMap Lample
  have hE_pos : ∀ d : D, d ≠ 0 → 0 < E d :=
    fun d hd => positiveEnergyOnEffectiveNumericalClasses Y Lample hGroth hLample d hd
  have hE_nonneg : ∀ d : D, 0 ≤ E d := by
    intro d
    by_cases hd : d = 0
    · rw [hd, map_zero]
    · exact le_of_lt (hE_pos d hd)
  have hE_fin_lt : ∀ d : D, {d' : D | E d' < E d}.Finite := by
    intro d
    exact (finite_ampleEnergy_sublevel Y hGroth Lample hLample (E d)).subset
      (fun d' hd' => show E d' ≤ E d from le_of_lt hd')
  let rankE : D → ℕ := fun d => ({d' : D | E d' < E d}).ncard
  refine ⟨E, rankE, hE_pos, hE_nonneg, ?_, ?_⟩
  · intro d₁ d₂ hlt
    have hss : {d' : D | E d' < E d₁} ⊂ {d' : D | E d' < E d₂} := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨fun d' hd' => lt_trans hd' hlt, ?_⟩
      intro heq
      have hmem : d₁ ∈ {d' : D | E d' < E d₂} := hlt
      rw [← heq] at hmem
      exact lt_irrefl _ (show E d₁ < E d₁ from hmem)
    exact Set.ncard_lt_ncard hss (hE_fin_lt d₂)
  · intro d₁ d₂ heq
    simp [rankE, heq]

/-- Specialization of `ordinaryFourierSolutionRawTerm` to the exponent map `d ↦ (d, 0)` into
`D × ℤ`. -/
private def ordinaryRawTerm
    {A H D I J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
    [AddCommMonoid D] [LinearOrder I] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (char : D → A)
    (b : Module.Basis I A H)
    (deg : I → ℕ)
    (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H)
    (τ0 : (D × ℤ) → (J →₀ ℕ) → H)
    (v : (D × ℤ) → (J →₀ ℕ) → Polynomial H)
    (l : D × ℤ) (m : J →₀ ℕ) (z : ℤ)
    (t : D × ℕ × I × ((D × ℤ) × (J →₀ ℕ)) × List (I × ((D × ℤ) × (J →₀ ℕ)))) : H :=
  ordinaryFourierSolutionRawTerm bulkDegree (fun d => (d, (0 : ℤ))) char b deg B cor τ0 v l m z t

/-- Non-vanishing index and additive energy/degree invariants of `ordinaryRawTerm` in the
general setting of its definition: `ordinaryFourierSolutionRawTerm` specialized to
`d ↦ (d, 0)`. -/
private theorem ordinaryRawTerm_invariants
    {A H D I J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
    [AddCommMonoid D] [LinearOrder I] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (char : D → A)
    (b : Module.Basis I A H)
    (deg : I → ℕ)
    (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H)
    (E : D →+ ℝ)
    (τ0 : (D × ℤ) → (J →₀ ℕ) → H)
    (v : (D × ℤ) → (J →₀ ℕ) → Polynomial H)
    (hτ0 : τ0 (0, 0) 0 = 0)
    (hsupp : ∀ x m', x.2 < 0 ∨ (∃ j, Odd (bulkDegree j) ∧ 1 < m' j) → τ0 x m' = 0 ∧ v x m' = 0)
    (l : D × ℤ) (m : J →₀ ℕ) (z : ℤ)
    (t : D × ℕ × I ×
      ((D × ℤ) × (J →₀ ℕ)) ×
      List (I × ((D × ℤ) × (J →₀ ℕ))))
    (ht : ordinaryRawTerm bulkDegree char b deg B cor τ0 v l m z t ≠ 0) :
    let d := t.1
    let k := t.2.1
    let vIndex := t.2.2.2.1
    let factors := t.2.2.2.2
    (d, (0 : ℤ)) + vIndex.1 + (factors.map fun x => x.2.1).sum = l ∧
    vIndex.2 + (factors.map fun x => x.2.2).sum = m ∧
    z ≤ (k : ℤ) ∧
    0 ≤ vIndex.1.2 ∧
    (v vIndex.1 vIndex.2).coeff k ≠ 0 ∧
    (∀ x ∈ factors, 0 ≤ x.2.1.2 ∧ x.2 ≠ ((0, 0), 0) ∧ τ0 x.2.1 x.2.2 ≠ 0) ∧
    E d + E vIndex.1.1 + (factors.map fun x => E x.2.1.1).sum = E l.1 ∧
    vIndex.1.2.toNat + (factors.map fun x => x.2.1.2.toNat).sum = l.2.toNat ∧
    vIndex.2.sum (fun _ n => n) + (factors.map fun x => x.2.2.sum (fun _ n => n)).sum =
      m.sum (fun _ n => n) := by
  let S := (D × ℤ) × (J →₀ ℕ)
  rcases t with ⟨d, k, a, vIndex, factors⟩
  dsimp only at ht ⊢
  have hguard : ¬ ((d, (0 : ℤ)) + ((vIndex :: factors.map Prod.snd).map Prod.fst).sum ≠ l ∨
      ((vIndex :: factors.map Prod.snd).map Prod.snd).sum ≠ m ∨
      (k : ℤ) < z ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
      (∃ j, Odd (bulkDegree j) ∧ 1 < m j)) := by
    intro hg
    apply ht
    rw [ordinaryRawTerm, ordinaryFourierSolutionRawTerm_def]
    dsimp only
    exact ite_eq_left hg
  push Not at hguard
  obtain ⟨hl_eq, hm_eq, hkz, _, _⟩ := hguard
  have hl_eq' : (d, (0 : ℤ)) + vIndex.1 + (factors.map fun (x : I × S) => x.2.1).sum = l := by
    simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, add_assoc] using hl_eq
  have hm_eq' : vIndex.2 + (factors.map fun (x : I × S) => x.2.2).sum = m := by
    simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using hm_eq
  have hv_ne : (v vIndex.1 vIndex.2).coeff k ≠ 0 := by
    intro hvc
    apply ht
    rw [ordinaryRawTerm, ordinaryFourierSolutionRawTerm_def]
    dsimp only
    split_ifs
    · rfl
    · simp [hvc]
  have hv2_nonneg : 0 ≤ vIndex.1.2 := by
    by_contra hlt
    push Not at hlt
    have hvv := (hsupp vIndex.1 vIndex.2 (Or.inl hlt)).2
    apply hv_ne
    simp [hvv]
  have hfac_props : ∀ x ∈ factors, 0 ≤ x.2.1.2 ∧ x.2 ≠ ((0, 0), 0) ∧ τ0 x.2.1 x.2.2 ≠ 0 := by
    intro x hx
    have hτx_ne : τ0 x.2.1 x.2.2 ≠ 0 := by
      intro htx
      apply ht
      have hprod0 : (factors.map fun y => b.repr (τ0 y.2.1 y.2.2) y.1).prod = 0 := by
        apply List.prod_eq_zero
        exact List.mem_map.mpr ⟨x, hx, by simp [htx]⟩
      rw [ordinaryRawTerm, ordinaryFourierSolutionRawTerm_def]
      dsimp only
      split_ifs
      · rfl
      · simp [hprod0]
    have hx2_nonneg : 0 ≤ x.2.1.2 := by
      by_contra hlt
      push Not at hlt
      exact hτx_ne (hsupp x.2.1 x.2.2 (Or.inl hlt)).1
    have hx_ne : x.2 ≠ ((0, 0), 0) := by
      intro hx0
      apply hτx_ne
      rw [show x.2.1 = (0, 0) from congrArg Prod.fst hx0,
          show x.2.2 = 0 from congrArg Prod.snd hx0]
      exact hτ0
    exact ⟨hx2_nonneg, hx_ne, hτx_ne⟩
  have hE_sum : E d + E vIndex.1.1 + (factors.map fun x => E x.2.1.1).sum = E l.1 := by
    have hsum_fst : ∀ ls : List (I × S),
        (ls.map fun (x : I × S) => x.2.1).sum.1 = (ls.map fun (x : I × S) => x.2.1.1).sum := by
      intro ls
      induction ls with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons]
        exact congrArg (y.2.1.1 + ·) ihy
    have h1 : d + vIndex.1.1 + (factors.map fun (x : I × S) => x.2.1.1).sum = l.1 := by
      have hfst := congrArg Prod.fst hl_eq'
      change d + vIndex.1.1 + (factors.map fun (x : I × S) => x.2.1).sum.1 = l.1 at hfst
      rwa [hsum_fst] at hfst
    have hmap_sum : ∀ ls : List (I × S),
        E (ls.map fun (x : I × S) => x.2.1.1).sum = (ls.map fun (x : I × S) => E x.2.1.1).sum := by
      intro ls; induction ls with | nil => simp | cons y ys ihy => simp [map_add, ihy]
    rw [← h1, map_add, map_add, hmap_sum]
  have hZ_sum : vIndex.1.2.toNat + (factors.map fun x => x.2.1.2.toNat).sum = l.2.toNat := by
    have hsum_snd : ∀ ls : List (I × S),
        (ls.map fun (x : I × S) => x.2.1).sum.2 = (ls.map fun (x : I × S) => x.2.1.2).sum := by
      intro ls
      induction ls with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons]
        exact congrArg (y.2.1.2 + ·) ihy
    have h2 : vIndex.1.2 + (factors.map fun (x : I × S) => x.2.1.2).sum = l.2 := by
      have hsnd := congrArg Prod.snd hl_eq'
      change (0 : ℤ) + vIndex.1.2 + (factors.map fun (x : I × S) => x.2.1).sum.2 = l.2 at hsnd
      rw [zero_add, hsum_snd] at hsnd
      exact hsnd
    have htoNat : ∀ ls : List (I × S), (∀ x ∈ ls, 0 ≤ x.2.1.2) →
        (ls.map fun (x : I × S) => x.2.1.2).sum.toNat =
          (ls.map fun (x : I × S) => x.2.1.2.toNat).sum ∧
        0 ≤ (ls.map fun (x : I × S) => x.2.1.2).sum := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons y ys ihy =>
        intro hys
        have hy0 := hys y (List.mem_cons_self ..)
        obtain ⟨htn, hnn⟩ := ihy (fun z hz => hys z (List.mem_cons_of_mem _ hz))
        refine ⟨?_, add_nonneg hy0 hnn⟩
        simp only [List.map_cons, List.sum_cons]
        omega
    obtain ⟨htn, hnn⟩ := htoNat factors (fun x hx => (hfac_props x hx).1)
    rw [← h2, ← htn]
    omega
  have hM_sum : vIndex.2.sum (fun _ n => n) +
      (factors.map fun x => x.2.2.sum (fun _ n => n)).sum = m.sum (fun _ n => n) := by
    have hfs : ∀ ls : List (I × S),
        (ls.map fun (x : I × S) => x.2.2).sum.sum (fun (_ : J) (n : ℕ) => n) =
          (ls.map fun (x : I × S) => x.2.2.sum (fun _ n => n)).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons]
        exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).trans (by rw [ihy])
    rw [← hm_eq', ← hfs]
    exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
  exact ⟨hl_eq', hm_eq', hkz, hv2_nonneg, hv_ne, hfac_props, hE_sum, hZ_sum, hM_sum⟩

/-- Uniqueness of normalized zero-constant-term factors `(τ₀, v)` for
`OrdinaryFourierSolutionValue`. -/
theorem ordinaryFourierSolutionValue_unique
    (Y : SmoothProjectiveComplexVariety)
    {J : Type} [LinearOrder J] (bulkDegree : J → ℤ)
    (char : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hchar0 : char 0 = 1)
    (c : ℂ) (hc : c ≠ 0)
    (N : ℕ) (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hdeg : ∀ a, ∃ x, b a = DirectSum.of _ (deg a) x)
    {τ₀₁ τ₀₂ : (effectiveNumericalCurveClasses Y.structureMap × ℤ) → (J →₀ ℕ) →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    {v₁ v₂ : (effectiveNumericalCurveClasses Y.structureMap × ℤ) → (J →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    (mid : (effectiveNumericalCurveClasses Y.structureMap × ℤ) → (J →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ₁0 : τ₀₁ (0, 0) 0 = 0) (hτ₂0 : τ₀₂ (0, 0) 0 = 0)
    (hv₁0 : v₁ (0, 0) 0 = Polynomial.C (c • (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
    (hv₂0 : v₂ (0, 0) 0 = Polynomial.C (c • (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
    (hsupp₁ : ∀ x m, x.2 < 0 ∨ (∃ j, Odd (bulkDegree j) ∧ 1 < m j) →
      τ₀₁ x m = 0 ∧ v₁ x m = 0)
    (hsupp₂ : ∀ x m, x.2 < 0 ∨ (∃ j, Odd (bulkDegree j) ∧ 1 < m j) →
      τ₀₂ x m = 0 ∧ v₂ x m = 0)
    (hord₁ : OrdinaryFourierSolutionValue Y bulkDegree (fun d => (d, 0)) char τ₀₁ v₁ mid)
    (hord₂ : OrdinaryFourierSolutionValue Y bulkDegree (fun d => (d, 0)) char τ₀₂ v₂ mid) :
    τ₀₁ = τ₀₂ ∧ v₁ = v₂ := by
  let T : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
  let D := effectiveNumericalCurveClasses Y.structureMap
  let S := (D × ℤ) × (J →₀ ℕ)
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let HCP : ℕ → Type := fun n =>
    ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
  simp only [ordinaryFourierSolutionValue_def_rawTerm] at hord₁ hord₂
  obtain ⟨B₁, cor₁, hIn₁, hCoeff₁⟩ := hord₁
  obtain ⟨B₂, cor₂, hIn₂, hCoeff₂⟩ := hord₂
  obtain ⟨huniq, hunit⟩ := ordinaryFundamentalSolutionInputs_unique_and_unit Y
  obtain ⟨hB_eq, hcor_eq⟩ := huniq B₁ B₂ cor₁ cor₂ hIn₁ hIn₂
  subst hB_eq
  subst hcor_eq
  have hcor_unit : ∀ u : H, cor₁ 0 0 [1, u] = B₁ u := hunit B₁ cor₁ hIn₁
  obtain ⟨M2, hM2⟩ := hIn₁.2.1 0 0 2
  have hM2_pair : ∀ x y : H, M2 ![x, y] = cor₁ 0 0 [x, y] := by
    intro x y; rw [hM2]; rfl
  obtain ⟨E, rankE, hE_pos, hE_nonneg, hrankE_lt, hrankE_eq⟩ := ample_energy_rank_exists Y
  let key : S → ℕ × ℕ := fun s => (rankE s.1.1, s.1.2.toNat + s.2.sum (fun _ k => k))
  let relS : S → S → Prop := InvImage (Prod.Lex (· < ·) (· < ·)) key
  have hrelS_wf : WellFounded relS :=
    InvImage.wf key (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  have hbulk_sort : ∀ (m : J →₀ ℕ),
      bulkKoszulSign bulkDegree (m.toMultiset.sort (· ≤ ·)).get = 1 := by
    intro m
    unfold bulkKoszulSign
    have hp : (m.toMultiset.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have hzero : (∑ a : Fin (m.toMultiset.sort (· ≤ ·)).length,
        ∑ b' : Fin (m.toMultiset.sort (· ≤ ·)).length,
          if a < b' ∧ Odd (bulkDegree ((m.toMultiset.sort (· ≤ ·)).get a)) ∧
            Odd (bulkDegree ((m.toMultiset.sort (· ≤ ·)).get b')) ∧
            (m.toMultiset.sort (· ≤ ·)).get b' < (m.toMultiset.sort (· ≤ ·)).get a
          then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b' _
      split_ifs with hcond
      · exfalso
        exact not_lt_of_ge (hp.rel_get_of_lt hcond.1) hcond.2.2.2
      · rfl
    rw [hzero, pow_zero]
  have hdeg_one : ∀ a : Fin N, b.repr (1 : H) a ≠ 0 → deg a = 0 := by
    intro a₀ ha₀
    by_contra hne
    have honeC : (1 : H) = DirectSum.of HCP 0 (T.singularCohomologyZeroOne (k := ℂ)) := by
      rw [DirectSum.one_def, HodgeAtoms.singularCohomology_gOne_eq]
    have hsum := b.sum_repr (1 : H)
    let proj : H →ₗ[ℂ] H :=
      (DirectSum.lof ℂ ℕ HCP (deg a₀)).comp (DirectSum.component ℂ ℕ HCP (deg a₀))
    have hproj1 : proj (1 : H) = 0 := by
      change DirectSum.of HCP (deg a₀) ((1 : H) (deg a₀)) = 0
      rw [honeC, DirectSum.of_eq_of_ne _ _ _ hne, map_zero]
    have hprojb : ∀ a : Fin N, proj (b a) = if deg a = deg a₀ then b a else 0 := by
      intro a
      obtain ⟨xa, hxa⟩ := hdeg a
      change DirectSum.of HCP (deg a₀) ((b a) (deg a₀)) = _
      rw [hxa]
      by_cases hda : deg a = deg a₀
      · rw [ite_eq_left hda, ← hda, DirectSum.of_eq_same]
      · rw [ite_eq_right hda, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hda), map_zero]
    have hcomb : ∑ a : Fin N, (if deg a = deg a₀ then b.repr (1 : H) a else 0) • b a = 0 := by
      calc ∑ a : Fin N, (if deg a = deg a₀ then b.repr (1 : H) a else 0) • b a
          = ∑ a : Fin N, b.repr (1 : H) a • proj (b a) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [hprojb a]
              split_ifs <;> simp
        _ = proj (∑ a : Fin N, b.repr (1 : H) a • b a) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun a _ => (map_smul proj _ _).symm
        _ = proj (1 : H) := by rw [hsum]
        _ = 0 := hproj1
    have hlin := congrArg (fun x => b.repr x a₀) hcomb
    simp only [map_sum, map_smul, map_zero, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finsupp.zero_apply] at hlin
    exact ha₀ hlin
  have hdesc_single : ∀ (odd : Fin N → Bool) (a' : Fin N) (f : List (Fin N) → Module.Dual ℂ H),
      descendantBulkCoefficient odd (Finsupp.single a' 1) f = f [a'] := by
    intro odd a' f
    unfold descendantBulkCoefficient
    have hneg : ¬ ∃ i ∈ (Finsupp.single a' 1).support, odd i = true ∧ 1 < Finsupp.single a' 1 i := by
      rintro ⟨i, -, -, hi⟩
      by_cases hia : i = a'
      · subst hia; simp at hi
      · simp [Finsupp.single_eq_of_ne hia] at hi
    rw [ite_eq_right hneg]
    have hletters : (Finsupp.single a' 1).toMultiset.toList = [a'] := by
      rw [Finsupp.toMultiset_single, one_nsmul, Multiset.toList_singleton]
    have hperm : ([a'] : List (Fin N)).permutations.toFinset = {[a']} := by
      ext w
      simp only [List.mem_toFinset, List.mem_permutations, Finset.mem_singleton]
      constructor
      · intro hp
        have hlen := hp.length_eq
        cases w with
        | nil => simp at hlen
        | cons x xs =>
          cases xs with
          | nil =>
            have hx : x ∈ ([a'] : List (Fin N)) := hp.subset (List.mem_cons_self ..)
            simp at hx
            simp [hx]
          | cons y ys => simp at hlen
      · rintro rfl
        exact List.Perm.refl _
    have hodd_zero : (([a'] : List (Fin N)).countP odd) *
        (([a'] : List (Fin N)).countP odd - 1) / 2 = 0 := by
      cases h : odd a' <;> simp [h]
    rw [hletters, hperm, Finset.sum_singleton, hodd_zero]
    simp
  have hCoeff₁' : ∀ l m z,
      (Function.support (ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m z)).Finite ∧
      mid l m z = ∑ᶠ t, ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m z t :=
    fun l m z => hCoeff₁ N b deg hdeg l m z
  have hCoeff₂' : ∀ l m z,
      (Function.support (ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m z)).Finite ∧
      mid l m z = ∑ᶠ t, ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m z t :=
    fun l m z => hCoeff₂ N b deg hdeg l m z
  have hlist_nonneg : ∀ ls : List (Fin N × S), 0 ≤ (ls.map fun x => E x.2.1.1).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hE_nonneg y.2.1.1) ihy
  have hlist_mem_le_E : ∀ (ls : List (Fin N × S)) (x : Fin N × S), x ∈ ls →
      E x.2.1.1 ≤ (ls.map fun y => E y.2.1.1).sum := by
    intro ls x hx
    induction ls with
    | nil => cases hx
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · linarith [hlist_nonneg ys]
      · linarith [hE_nonneg y.2.1.1, ihy hmem]
  have hlist_mem_le_N : ∀ (ls : List (Fin N × S)) (x : Fin N × S), x ∈ ls →
      x.2.1.2.toNat + x.2.2.sum (fun _ n => n) ≤
        (ls.map fun y => y.2.1.2.toNat).sum + (ls.map fun y => y.2.2.sum (fun _ n => n)).sum := by
    intro ls x hx
    induction ls with
    | nil => cases hx
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · have h := ihy hmem; omega
  have hlist_split : ∀ (ls : List (Fin N × S)) (x : Fin N × S), x ∈ ls →
      ∃ rest : List (Fin N × S),
        (ls.map fun y => E y.2.1.1).sum = E x.2.1.1 + (rest.map fun y => E y.2.1.1).sum ∧
        (ls.map fun y => y.2.1.2.toNat).sum = x.2.1.2.toNat + (rest.map fun y => y.2.1.2.toNat).sum ∧
        (ls.map fun y => y.2.2.sum (fun _ n => n)).sum =
          x.2.2.sum (fun _ n => n) + (rest.map fun y => y.2.2.sum (fun _ n => n)).sum ∧
        (∀ y ∈ rest, y ∈ ls) ∧
        (rest = [] → ls = [x]) := by
    intro ls x hx
    induction ls with
    | nil => cases hx
    | cons hd tl ihtl =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · refine ⟨tl, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · simp
        · intro y hy; exact List.mem_cons_of_mem _ hy
        · intro hnil; rw [hnil]
      · obtain ⟨rest, h1, h2, h3, h4, _⟩ := ihtl hmem
        refine ⟨hd :: rest, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons, h1]; ring
        · simp only [List.map_cons, List.sum_cons, h2]; omega
        · simp only [List.map_cons, List.sum_cons, h3]; omega
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hyr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (h4 y hyr)
        · intro hnil; cases hnil
  have hkey_pos : ∀ s' : S, 0 ≤ s'.1.2 → s' ≠ ((0, 0), 0) →
      0 < E s'.1.1 ∨ 0 < s'.1.2.toNat + s'.2.sum (fun _ n => n) := by
    intro s' hs2 hne
    by_cases hd0 : s'.1.1 = 0
    · right
      by_contra h0'
      push Not at h0'
      have hz0 : s'.1.2 = 0 := by omega
      have hm0 : s'.2 = 0 := by
        ext j
        have hj : s'.2 j ≤ s'.2.sum (fun _ n => n) := by
          by_cases hmem : j ∈ s'.2.support
          · exact Finset.single_le_sum (f := fun b => s'.2 b) (fun _ _ => Nat.zero_le _) hmem
          · simp [Finsupp.notMem_support_iff.mp hmem]
        change s'.2 j = 0
        omega
      exact hne (Prod.ext (Prod.ext hd0 hz0) hm0)
    · left; exact hE_pos s'.1.1 hd0
  have hpowers_zero : ∀ factors : List (Fin N × S),
      ((factors.map Prod.fst : Multiset (Fin N)).toFinsupp = 0) → factors = [] := by
    intro factors hp0
    cases factors with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hval := congrArg (fun f : Fin N →₀ ℕ => f x.1) hp0
      simp [Multiset.toFinsupp_apply] at hval
  have hsplit_finsum : ∀ (P : D × ℕ × Fin N × S × List (Fin N × S) → Prop) [DecidablePred P]
      (f : D × ℕ × Fin N × S × List (Fin N × S) → H),
      (Function.support f).Finite →
      (∑ᶠ t, f t) = (∑ᶠ t, if P t then f t else 0) + (∑ᶠ t, if ¬ P t then f t else 0) := by
    intro P _ f hfin
    have hf1 : (Function.support fun t => if P t then f t else 0).Finite :=
      hfin.subset (fun t ht => by
        simp only [Function.mem_support, ne_eq] at ht ⊢; intro h0'; exact ht (by simp [h0']))
    have hf2 : (Function.support fun t => if ¬ P t then f t else 0).Finite :=
      hfin.subset (fun t ht => by
        simp only [Function.mem_support, ne_eq] at ht ⊢; intro h0'; exact ht (by simp [h0']))
    calc (∑ᶠ t, f t)
        = ∑ᶠ t, ((if P t then f t else 0) + (if ¬ P t then f t else 0)) := by
            refine finsum_congr fun t => ?_
            by_cases hP : P t <;> simp [hP]
      _ = _ := finsum_add_distrib hf1 hf2
  -- Well-founded induction on `s = (l, m) : S`.
  have hmain : ∀ s : S, τ₀₁ s.1 s.2 = τ₀₂ s.1 s.2 ∧ v₁ s.1 s.2 = v₂ s.1 s.2 := by
    intro s
    refine hrelS_wf.induction
      (C := fun s : S => τ₀₁ s.1 s.2 = τ₀₂ s.1 s.2 ∧ v₁ s.1 s.2 = v₂ s.1 s.2) s ?_
    rintro ⟨l, m⟩ ih
    by_cases hvan : l.2 < 0 ∨ (∃ j, Odd (bulkDegree j) ∧ 1 < m j)
    · exact ⟨(hsupp₁ l m hvan).1.trans (hsupp₂ l m hvan).1.symm,
        (hsupp₁ l m hvan).2.trans (hsupp₂ l m hvan).2.symm⟩
    push Not at hvan
    obtain ⟨hl2_nonneg, hm_odd⟩ := hvan
    by_cases h0 : l = (0, 0) ∧ m = 0
    · rcases h0 with ⟨rfl, rfl⟩
      exact ⟨hτ₁0.trans hτ₂0.symm, hv₁0.trans hv₂0.symm⟩
    have hrel_of_le_pos : ∀ (s' : S) (rE : ℝ) (rN : ℕ),
        E s'.1.1 + rE = E l.1 → 0 ≤ rE →
        (s'.1.2.toNat + s'.2.sum (fun _ n => n)) + rN =
          l.2.toNat + m.sum (fun _ n => n) →
        (0 < rE ∨ 0 < rN) → relS s' (l, m) := by
      intro s' rE rN hEeq hrE hNeq hpos
      rcases hpos with hEpos | hNpos
      · exact Prod.Lex.left _ _ (hrankE_lt (by linarith))
      · by_cases hrE0 : rE = 0
        · have hEe : E s'.1.1 = E l.1 := by linarith
          change Prod.Lex (· < ·) (· < ·)
            (rankE s'.1.1, s'.1.2.toNat + s'.2.sum (fun _ k => k))
            (rankE l.1, l.2.toNat + m.sum (fun _ k => k))
          rw [hrankE_eq hEe]
          exact Prod.Lex.right _ (by omega)
        · exact Prod.Lex.left _ _ (hrankE_lt (by linarith [lt_of_le_of_ne hrE (Ne.symm hrE0)]))
    have hterm_congr : ∀ (z : ℤ) (t : D × ℕ × Fin N × S × List (Fin N × S)),
        relS t.2.2.2.1 (l, m) → (∀ x ∈ t.2.2.2.2, relS x.2 (l, m)) →
        ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m z t =
          ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m z t := by
      intro z t hv_rel hfac_rel
      rcases t with ⟨d, k, a, vIndex, factors⟩
      have hv_eq : v₁ vIndex.1 vIndex.2 = v₂ vIndex.1 vIndex.2 := (ih vIndex hv_rel).2
      have hmap_eq : (factors.map fun x => b.repr (τ₀₁ x.2.1 x.2.2) x.1) =
          (factors.map fun x => b.repr (τ₀₂ x.2.1 x.2.2) x.1) := by
        refine List.map_congr_left fun x hx => ?_
        rw [(ih x.2 (hfac_rel x hx)).1]
      rw [ordinaryRawTerm, ordinaryRawTerm, ordinaryFourierSolutionRawTerm_def,
        ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [hv_eq, hmap_eq]
    -- Part I: `v₁ l m = v₂ l m`.
    have hv_eq : v₁ l m = v₂ l m := by
      refine Polynomial.ext_iff.mpr fun p => ?_
      let IsLeadV : D × ℕ × Fin N × S × List (Fin N × S) → Prop :=
        fun t => t.1 = 0 ∧ t.2.1 = p ∧ t.2.2.2.1 = (l, m) ∧ t.2.2.2.2 = []
      have hsmallV :
          ∀ (τ0 : (D × ℤ) → (J →₀ ℕ) → H) (v : (D × ℤ) → (J →₀ ℕ) → Polynomial H)
            (_hτ0 : τ0 (0, 0) 0 = 0)
            (_hv0 : v (0, 0) 0 = Polynomial.C (c • (1 : H)))
            (_hsupp : ∀ x m', x.2 < 0 ∨ (∃ j, Odd (bulkDegree j) ∧ 1 < m' j) → τ0 x m' = 0 ∧ v x m' = 0)
            (t : D × ℕ × Fin N × S × List (Fin N × S)),
            ¬ IsLeadV t → ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ0 v l m (p : ℤ) t ≠ 0 →
            relS t.2.2.2.1 (l, m) ∧ ∀ x ∈ t.2.2.2.2, relS x.2 (l, m) := by
        intro τ0 v hτ0 hv0 hsupp t hnot ht
        obtain ⟨hl_eq, hm_eq, hkz, hv2_nn, hv_ne, hfac, hE_sum, hZ_sum, hM_sum⟩ :=
          ordinaryRawTerm_invariants bulkDegree char b deg B₁ cor₁ E τ0 v hτ0 hsupp l m (p : ℤ) t ht
        rcases t with ⟨d, k, a, vIndex, factors⟩
        dsimp only [IsLeadV] at hnot
        dsimp only at hl_eq hm_eq hkz hv2_nn hv_ne hfac hE_sum hZ_sum hM_sum ht ⊢
        have hpk : p < k := by
          by_contra hle
          have hkp : k = p := by omega
          have hzp : ((k : ℤ) - (p : ℤ)).toNat = 0 := by omega
          have hd_p : d = 0 ∧ ((factors.map Prod.fst : Multiset (Fin N)).toFinsupp = 0) := by
            by_contra hndp
            apply ht
            rw [ordinaryRawTerm, ordinaryFourierSolutionRawTerm_def]
            dsimp only
            split_ifs
            · rfl
            · rw [hzp]
              unfold genusZeroFundamentalSolution
              dsimp only
              rw [ite_eq_right hndp, smul_zero]
          have hfnil : factors = [] := hpowers_zero factors hd_p.2
          have hvidx : vIndex = (l, m) := by
            apply Prod.ext
            · simpa [hd_p.1, hfnil, Prod.mk_zero_zero] using hl_eq
            · simpa [hfnil] using hm_eq
          exact hnot ⟨hd_p.1, hkp, hvidx, hfnil⟩
        obtain ⟨s, hs⟩ : ∃ s : ℕ, ((k : ℤ) - (p : ℤ)).toNat = s + 1 := ⟨k - p - 1, by omega⟩
        have hndp : ¬ (d = 0 ∧ ((factors.map Prod.fst : Multiset (Fin N)).toFinsupp = 0)) := by
          intro hdp
          apply ht
          rw [ordinaryRawTerm, ordinaryFourierSolutionRawTerm_def]
          dsimp only
          split_ifs
          · rfl
          · rw [hs]
            unfold genusZeroFundamentalSolution
            dsimp only
            rw [ite_eq_left hdp, smul_zero]
        have hor : d ≠ 0 ∨ factors ≠ [] := by
          by_contra hboth
          push Not at hboth
          exact hndp ⟨hboth.1, by simp [hboth.2]⟩
        change vIndex.1.2.toNat + (factors.map fun (x : Fin N × S) => x.2.1.2.toNat).sum =
          l.2.toNat at hZ_sum
        change vIndex.2.sum (fun _ n => n) +
          (factors.map fun (x : Fin N × S) => x.2.2.sum (fun _ n => n)).sum =
            m.sum (fun _ n => n) at hM_sum
        constructor
        · refine hrel_of_le_pos vIndex (E d + (factors.map fun x => E x.2.1.1).sum)
            ((factors.map fun x => x.2.1.2.toNat).sum + (factors.map fun x => x.2.2.sum (fun _ n => n)).sum)
            (by linarith) (add_nonneg (hE_nonneg d) (hlist_nonneg factors)) (by omega) ?_
          rcases hor with hdne | hfne
          · left; linarith [hE_pos d hdne, hlist_nonneg factors]
          · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil factors hfne
            rcases hkey_pos x.2 (hfac x hx).1 (hfac x hx).2.1 with hEx | hNx
            · left; linarith [hE_nonneg d, hlist_mem_le_E factors x hx]
            · right; have hle := hlist_mem_le_N factors x hx; omega
        · intro x hx
          have hvidx_ne : vIndex ≠ ((0, 0), 0) := by
            intro hv0'
            apply hv_ne
            rw [show vIndex.1 = (0, 0) from congrArg Prod.fst hv0',
                show vIndex.2 = 0 from congrArg Prod.snd hv0', hv0, Polynomial.coeff_C,
                ite_eq_right (by omega)]
          obtain ⟨rest, hEr, hZr, hMr, _, _⟩ := hlist_split factors x hx
          refine hrel_of_le_pos x.2 (E d + E vIndex.1.1 + (rest.map fun y => E y.2.1.1).sum)
            (vIndex.1.2.toNat + vIndex.2.sum (fun _ n => n) +
              (rest.map fun y => y.2.1.2.toNat).sum + (rest.map fun y => y.2.2.sum (fun _ n => n)).sum)
            (by linarith)
            (add_nonneg (add_nonneg (hE_nonneg d) (hE_nonneg vIndex.1.1)) (hlist_nonneg rest))
            (by omega) ?_
          rcases hkey_pos vIndex hv2_nn hvidx_ne with hEv | hNv
          · left; linarith [hE_nonneg d, hlist_nonneg rest]
          · right; omega
      have hnonlead : ∀ t, ¬ IsLeadV t →
          ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m (p : ℤ) t =
            ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m (p : ℤ) t := by
        intro t hnot
        by_cases h1 : ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m (p : ℤ) t = 0
        · by_cases h2 : ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m (p : ℤ) t = 0
          · exact h1.trans h2.symm
          · obtain ⟨hv_r, hf_r⟩ := hsmallV τ₀₂ v₂ hτ₂0 hv₂0 hsupp₂ t hnot h2
            exact hterm_congr (p : ℤ) t hv_r hf_r
        · obtain ⟨hv_r, hf_r⟩ := hsmallV τ₀₁ v₁ hτ₁0 hv₁0 hsupp₁ t hnot h1
          exact hterm_congr (p : ℤ) t hv_r hf_r
      have hlead_eval : ∀ (τ0 : (D × ℤ) → (J →₀ ℕ) → H) (v : (D × ℤ) → (J →₀ ℕ) → Polynomial H),
          (∑ᶠ t, if IsLeadV t then ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ0 v l m (p : ℤ) t else 0) =
            (v l m).coeff p := by
        intro τ0 v
        let embed : Fin N → D × ℕ × Fin N × S × List (Fin N × S) :=
          fun a => ((0 : D), p, a, (l, m), [])
        have hinj : Function.Injective embed := fun _ _ heq => congrArg (fun t => t.2.2.1) heq
        have hsub : Function.support
            (fun t => if IsLeadV t then ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ0 v l m (p : ℤ) t else 0) ⊆
            ((Finset.univ.image embed : Finset _) : Set _) := by
          intro t ht
          simp only [Function.mem_support, ne_eq] at ht
          have hL : IsLeadV t := by by_contra hnL; exact ht (ite_eq_right hnL)
          rcases t with ⟨d, k, a, vIndex, factors⟩
          rcases hL with ⟨rfl, rfl, rfl, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
        rw [finsum_eq_sum_of_support_subset _ hsub,
          Finset.sum_image (fun _ _ _ _ h => hinj h)]
        have hterm_lead : ∀ a : Fin N,
            (if IsLeadV (embed a) then
              ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ0 v l m (p : ℤ) (embed a) else 0) =
              (b.repr ((v l m).coeff p) a) • b a := by
          intro a
          rw [ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
          have hno_odd : ¬ ∃ j, Odd (bulkDegree j) ∧ 1 < m j := by
            rintro ⟨j, hj, h1⟩; exact not_lt_of_ge (hm_odd j hj) h1
          have hguard_false : ¬ (((0 : D), (0 : ℤ)) +
              (((l, m) :: ([] : List (Fin N × S)).map Prod.snd).map Prod.fst).sum ≠ l ∨
              (((l, m) :: ([] : List (Fin N × S)).map Prod.snd).map Prod.snd).sum ≠ m ∨
              (p : ℤ) < (p : ℤ) ∨ ¬ (([] : List (Fin N × S)).map Prod.fst).Pairwise (· ≤ ·) ∨
              (∃ j, Odd (bulkDegree j) ∧ 1 < m j)) := by
            simp [Prod.mk_zero_zero, hno_odd]
          dsimp only [embed]
          rw [ordinaryRawTerm, ordinaryFourierSolutionRawTerm_def]
          dsimp only
          rw [ite_eq_right hguard_false]
          have hword_v : (((l, m) :: ([] : List (Fin N × S)).map Prod.snd).flatMap
              fun (x : S) => x.2.toMultiset.sort (· ≤ ·)) = m.toMultiset.sort (· ≤ ·) := by simp
          rw [hword_v, hbulk_sort m]
          simp only [List.map_nil, Int.cast_one, hchar0, one_mul, List.prod_nil, mul_one, sub_self,
            Int.toNat_zero, Multiset.coe_nil, map_zero, genusZeroFundamentalSolution, and_self,
            ↓reduceIte]
        simp_rw [hterm_lead]
        exact b.sum_repr ((v l m).coeff p)
      obtain ⟨hfin1, hmid1⟩ := hCoeff₁' l m (p : ℤ)
      obtain ⟨hfin2, hmid2⟩ := hCoeff₂' l m (p : ℤ)
      have hsum_eq :
          (∑ᶠ t, ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m (p : ℤ) t) =
          (∑ᶠ t, ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m (p : ℤ) t) :=
        hmid1.symm.trans hmid2
      rw [hsplit_finsum IsLeadV _ hfin1, hsplit_finsum IsLeadV _ hfin2,
        hlead_eval τ₀₁ v₁, hlead_eval τ₀₂ v₂] at hsum_eq
      have htail_eq :
          (∑ᶠ t, if ¬ IsLeadV t then ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m (p : ℤ) t else 0) =
          (∑ᶠ t, if ¬ IsLeadV t then ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m (p : ℤ) t else 0) := by
        refine finsum_congr fun t => ?_
        by_cases hL : IsLeadV t
        · simp [hL]
        · simp [hL, hnonlead t hL]
      rw [htail_eq] at hsum_eq
      exact add_right_cancel hsum_eq
    -- Part II: `τ₀₁ l m = τ₀₂ l m`.
    have hτ_eq : τ₀₁ l m = τ₀₂ l m := by
      let IsLeadTau : D × ℕ × Fin N × S × List (Fin N × S) → Prop :=
        fun t => t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2.2.1 = ((0, 0), 0) ∧
          ∃ a' : Fin N, t.2.2.2.2 = [(a', (l, m))]
      have hsmallTau :
          ∀ (τ0 : (D × ℤ) → (J →₀ ℕ) → H) (v : (D × ℤ) → (J →₀ ℕ) → Polynomial H)
            (_hτ0 : τ0 (0, 0) 0 = 0)
            (_hv0 : v (0, 0) 0 = Polynomial.C (c • (1 : H)))
            (_hsupp : ∀ x m', x.2 < 0 ∨ (∃ j, Odd (bulkDegree j) ∧ 1 < m' j) → τ0 x m' = 0 ∧ v x m' = 0)
            (t : D × ℕ × Fin N × S × List (Fin N × S)),
            ¬ IsLeadTau t → ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ0 v l m (-1) t ≠ 0 →
            relS t.2.2.2.1 (l, m) ∧ ∀ x ∈ t.2.2.2.2, relS x.2 (l, m) := by
        intro τ0 v hτ0 hv0 hsupp t hnot ht
        obtain ⟨hl_eq, hm_eq, hkz, hv2_nn, hv_ne, hfac, hE_sum, hZ_sum, hM_sum⟩ :=
          ordinaryRawTerm_invariants bulkDegree char b deg B₁ cor₁ E τ0 v hτ0 hsupp l m (-1) t ht
        rcases t with ⟨d, k, a, vIndex, factors⟩
        dsimp only [IsLeadTau] at hnot
        dsimp only at hl_eq hm_eq hkz hv2_nn hv_ne hfac hE_sum hZ_sum hM_sum ht ⊢
        have hzp : ((k : ℤ) - (-1 : ℤ)).toNat = k + 1 := by omega
        have hndp : ¬ (d = 0 ∧ ((factors.map Prod.fst : Multiset (Fin N)).toFinsupp = 0)) := by
          intro hdp
          apply ht
          rw [ordinaryRawTerm, ordinaryFourierSolutionRawTerm_def]
          dsimp only
          split_ifs
          · rfl
          · rw [hzp]
            unfold genusZeroFundamentalSolution
            dsimp only
            rw [ite_eq_left hdp, smul_zero]
        have hor : d ≠ 0 ∨ factors ≠ [] := by
          by_contra hboth
          push Not at hboth
          exact hndp ⟨hboth.1, by simp [hboth.2]⟩
        change vIndex.1.2.toNat + (factors.map fun (x : Fin N × S) => x.2.1.2.toNat).sum =
          l.2.toNat at hZ_sum
        change vIndex.2.sum (fun _ n => n) +
          (factors.map fun (x : Fin N × S) => x.2.2.sum (fun _ n => n)).sum =
            m.sum (fun _ n => n) at hM_sum
        constructor
        · refine hrel_of_le_pos vIndex (E d + (factors.map fun x => E x.2.1.1).sum)
            ((factors.map fun x => x.2.1.2.toNat).sum + (factors.map fun x => x.2.2.sum (fun _ n => n)).sum)
            (by linarith) (add_nonneg (hE_nonneg d) (hlist_nonneg factors)) (by omega) ?_
          rcases hor with hdne | hfne
          · left; linarith [hE_pos d hdne, hlist_nonneg factors]
          · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil factors hfne
            rcases hkey_pos x.2 (hfac x hx).1 (hfac x hx).2.1 with hEx | hNx
            · left; linarith [hE_nonneg d, hlist_mem_le_E factors x hx]
            · right; have hle := hlist_mem_le_N factors x hx; omega
        · intro x hx
          obtain ⟨rest, hEr, hZr, hMr, hrest_mem, hrest_nil⟩ := hlist_split factors x hx
          let rE : ℝ := E d + E vIndex.1.1 + (rest.map fun y => E y.2.1.1).sum
          let rN : ℕ := vIndex.1.2.toNat + vIndex.2.sum (fun _ n => n) +
            (rest.map fun y => y.2.1.2.toNat).sum + (rest.map fun y => y.2.2.sum (fun _ n => n)).sum
          have hrE_nn : 0 ≤ rE :=
            add_nonneg (add_nonneg (hE_nonneg d) (hE_nonneg vIndex.1.1)) (hlist_nonneg rest)
          by_cases hpos : 0 < rE ∨ 0 < rN
          · exact hrel_of_le_pos x.2 rE rN (by dsimp only [rE]; linarith) hrE_nn
              (by dsimp only [rN]; omega) hpos
          · exfalso
            push Not at hpos
            have hrE0 : rE = 0 := le_antisymm hpos.1 hrE_nn
            have hrN0 : rN = 0 := Nat.eq_zero_of_le_zero hpos.2
            have hEd0 : E d = 0 := by
              have := hE_nonneg d; have := hE_nonneg vIndex.1.1; have := hlist_nonneg rest
              dsimp only [rE] at hrE0; linarith
            have hd0 : d = 0 := by by_contra hdne; linarith [hE_pos d hdne]
            have hEv0 : E vIndex.1.1 = 0 := by
              have := hE_nonneg d; have := hE_nonneg vIndex.1.1; have := hlist_nonneg rest
              dsimp only [rE] at hrE0; linarith
            have hvidx0 : vIndex = ((0, 0), 0) := by
              by_contra hvne
              rcases hkey_pos vIndex hv2_nn hvne with hEv | hNv
              · linarith
              · dsimp only [rN] at hrN0; omega
            have hrest0 : rest = [] := by
              cases hrc : rest with
              | nil => rfl
              | cons y ys =>
                have hy_mem : y ∈ factors := hrest_mem y (by rw [hrc]; exact List.mem_cons_self ..)
                rcases hkey_pos y.2 (hfac y hy_mem).1 (hfac y hy_mem).2.1 with hEy | hNy
                · have hEy_le : E y.2.1.1 ≤ (rest.map fun u => E u.2.1.1).sum :=
                    hlist_mem_le_E rest y (by rw [hrc]; exact List.mem_cons_self ..)
                  have := hE_nonneg d; have := hE_nonneg vIndex.1.1
                  dsimp only [rE] at hrE0; linarith
                · have hNy_le := hlist_mem_le_N rest y (by rw [hrc]; exact List.mem_cons_self ..)
                  dsimp only [rN] at hrN0; omega
            have hfac_eq : factors = [x] := hrest_nil hrest0
            have hx2_eq : x.2 = (l, m) := by
              apply Prod.ext
              · simpa [hd0, hvidx0, hfac_eq, Prod.mk_zero_zero] using hl_eq
              · simpa [hvidx0, hfac_eq] using hm_eq
            have hk0 : k = 0 := by
              by_contra hkne
              apply hv_ne
              rw [show vIndex.1 = (0, 0) from congrArg Prod.fst hvidx0,
                  show vIndex.2 = 0 from congrArg Prod.snd hvidx0, hv0, Polynomial.coeff_C,
                  ite_eq_right hkne]
            exact hnot ⟨hd0, hk0, hvidx0, x.1, by rw [hfac_eq, ← hx2_eq]⟩
      have hnonlead : ∀ t, ¬ IsLeadTau t →
          ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m (-1) t =
            ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m (-1) t := by
        intro t hnot
        by_cases h1 : ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m (-1) t = 0
        · by_cases h2 : ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m (-1) t = 0
          · exact h1.trans h2.symm
          · obtain ⟨hv_r, hf_r⟩ := hsmallTau τ₀₂ v₂ hτ₂0 hv₂0 hsupp₂ t hnot h2
            exact hterm_congr (-1) t hv_r hf_r
        · obtain ⟨hv_r, hf_r⟩ := hsmallTau τ₀₁ v₁ hτ₁0 hv₁0 hsupp₁ t hnot h1
          exact hterm_congr (-1) t hv_r hf_r
      have hlead_eval : ∀ (τ0 : (D × ℤ) → (J →₀ ℕ) → H) (v : (D × ℤ) → (J →₀ ℕ) → Polynomial H),
          v (0, 0) 0 = Polynomial.C (c • (1 : H)) →
          (∑ᶠ t, if IsLeadTau t then ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ0 v l m (-1) t else 0) =
            c • τ0 l m := by
        intro τ0 v hv0
        let embed : Fin N × Fin N → D × ℕ × Fin N × S × List (Fin N × S) :=
          fun p => ((0 : D), 0, p.1, ((0, 0), 0), [(p.2, (l, m))])
        have hinj : Function.Injective embed := by
          intro p₁ p₂ heq
          have h1 : p₁.1 = p₂.1 := congrArg (fun t => t.2.2.1) heq
          have h2 : [(p₁.2, (l, m))] = [(p₂.2, (l, m))] := congrArg (fun t => t.2.2.2.2) heq
          exact Prod.ext h1 (congrArg Prod.fst (List.cons.inj h2).1)
        have hsub : Function.support
            (fun t => if IsLeadTau t then ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ0 v l m (-1) t else 0) ⊆
            ((Finset.univ.image embed : Finset _) : Set _) := by
          intro t ht
          simp only [Function.mem_support, ne_eq] at ht
          have hL : IsLeadTau t := by by_contra hnL; exact ht (ite_eq_right hnL)
          rcases t with ⟨d, k, a, vIndex, factors⟩
          rcases hL with ⟨rfl, rfl, rfl, a', rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, a'), Finset.mem_univ (a, a'), rfl⟩)
        rw [finsum_eq_sum_of_support_subset _ hsub,
          Finset.sum_image (fun _ _ _ _ h => hinj h),
          Fintype.sum_prod_type]
        have hterm_lead : ∀ a a' : Fin N,
            (if IsLeadTau (embed (a, a')) then
              ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ0 v l m (-1) (embed (a, a')) else 0) =
              c • B₁.symm (M2 ![(b.repr (1 : H) a) • b a, (b.repr (τ0 l m) a') • b a']) := by
          intro a a'
          rw [ite_eq_left ⟨rfl, rfl, rfl, a', rfl⟩]
          have hno_odd : ¬ ∃ j, Odd (bulkDegree j) ∧ 1 < m j := by
            rintro ⟨j, hj, h1⟩; exact not_lt_of_ge (hm_odd j hj) h1
          have hpow_single : (([a'] : List (Fin N)) : Multiset (Fin N)).toFinsupp =
              Finsupp.single a' 1 := by
            ext i
            simp [Finsupp.single_apply]
          have hsingle_ne : Finsupp.single a' (1 : ℕ) ≠ 0 := by
            intro h0'
            have := congrArg (fun f : Fin N →₀ ℕ => f a') h0'
            simp at this
          have hM2_smul :
              M2 ![(b.repr (1 : H) a) • b a, (b.repr (τ0 l m) a') • b a'] =
                (b.repr (1 : H) a * b.repr (τ0 l m) a') • M2 ![b a, b a'] := by
            have h1 : (![(b.repr (1 : H) a) • b a, (b.repr (τ0 l m) a') • b a'] : Fin 2 → H) =
                Function.update ![b a, (b.repr (τ0 l m) a') • b a'] 0 ((b.repr (1 : H) a) • b a) := by
              funext i; fin_cases i <;> rfl
            have h1' : (![b a, (b.repr (τ0 l m) a') • b a'] : Fin 2 → H) =
                Function.update ![b a, (b.repr (τ0 l m) a') • b a'] 0 (b a) := by
              funext i; fin_cases i <;> rfl
            have h2 : (![b a, (b.repr (τ0 l m) a') • b a'] : Fin 2 → H) =
                Function.update ![b a, b a'] 1 ((b.repr (τ0 l m) a') • b a') := by
              funext i; fin_cases i <;> rfl
            have h2' : (![b a, b a'] : Fin 2 → H) = Function.update ![b a, b a'] 1 (b a') := by
              funext i; fin_cases i <;> rfl
            rw [h1, M2.map_update_smul, ← h1', h2, M2.map_update_smul, ← h2', smul_smul]
            rfl
          rw [hM2_smul, map_smul, smul_smul, hM2_pair]
          have hpair_single : ([a'] : List (Fin N)).Pairwise (· ≤ ·) :=
            List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
          have hguard_false : ¬ (((0 : D), (0 : ℤ)) +
              ((((0, 0), 0) :: [(a', (l, m))].map Prod.snd).map Prod.fst).sum ≠ l ∨
              ((((0, 0), 0) :: [(a', (l, m))].map Prod.snd).map Prod.snd).sum ≠ m ∨
              ((0 : ℕ) : ℤ) < -1 ∨ ¬ ([(a', (l, m))].map Prod.fst).Pairwise (· ≤ ·) ∨
              (∃ j, Odd (bulkDegree j) ∧ 1 < m j)) := by
            simp [Prod.mk_zero_zero, hno_odd]
          dsimp only [embed]
          rw [ordinaryRawTerm, ordinaryFourierSolutionRawTerm_def]
          dsimp only
          rw [ite_eq_right hguard_false]
          by_cases ha1 : b.repr (1 : H) a = 0
          · simp [hv0, map_smul, ha1]
          · have hda0 : deg a = 0 := hdeg_one a ha1
            have hodd_a : decide (deg a % 2 = 1) = false := by simp [hda0]
            have hword_tau : (((((0, 0), 0) : S) :: [(a', (l, m))].map Prod.snd).flatMap
                fun (x : S) => x.2.toMultiset.sort (· ≤ ·)) = m.toMultiset.sort (· ≤ ·) := by
              simp
            have htoNat1 : (((0 : ℕ) : ℤ) - (-1 : ℤ)).toNat = 1 := by decide
            have hcoeff_val : b.repr ((v (0, 0) 0).coeff 0) a = c * b.repr (1 : H) a := by
              rw [hv0, Polynomial.coeff_C_zero, map_smul, Finsupp.smul_apply, smul_eq_mul]
            rw [hword_tau, hbulk_sort m, hcoeff_val, htoNat1]
            simp only [List.map_cons, List.map_nil, Int.cast_one, hchar0, one_mul,
              List.prod_cons, List.prod_nil, mul_one, hpow_single, genusZeroFundamentalSolution,
              hsingle_ne, and_false, ↓reduceIte, hodd_a, Bool.false_eq_true, pow_zero, one_smul,
              hdesc_single, mul_assoc]
        simp_rw [hterm_lead]
        have hsum_inner : ∀ a : Fin N,
            (∑ a' : Fin N, c • B₁.symm (M2 ![(b.repr (1 : H) a) • b a, (b.repr (τ0 l m) a') • b a'])) =
              c • B₁.symm (M2 ![(b.repr (1 : H) a) • b a, τ0 l m]) := by
          intro a
          rw [← Finset.smul_sum, ← map_sum]
          congr 2
          have hupd : (![(b.repr (1 : H) a) • b a, τ0 l m] : Fin 2 → H) =
              Function.update ![(b.repr (1 : H) a) • b a, 0] 1 (∑ a' : Fin N, (b.repr (τ0 l m) a') • b a') := by
            funext i; fin_cases i
            · rfl
            · simp [b.sum_repr]
          rw [hupd, M2.map_update_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          congr 1; funext i; fin_cases i <;> rfl
        simp_rw [hsum_inner]
        rw [← Finset.smul_sum, ← map_sum]
        have hupd0 : (![(1 : H), τ0 l m] : Fin 2 → H) =
            Function.update ![(0 : H), τ0 l m] 0 (∑ a : Fin N, (b.repr (1 : H) a) • b a) := by
          funext i; fin_cases i
          · simp [b.sum_repr]
          · rfl
        have hsum_outer :
            (∑ a : Fin N, M2 ![(b.repr (1 : H) a) • b a, τ0 l m]) = M2 ![(1 : H), τ0 l m] := by
          rw [hupd0, M2.map_update_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1; funext i; fin_cases i <;> rfl
        rw [hsum_outer, hM2_pair, hcor_unit, LinearEquiv.symm_apply_apply]
      obtain ⟨hfin1, hmid1⟩ := hCoeff₁' l m (-1)
      obtain ⟨hfin2, hmid2⟩ := hCoeff₂' l m (-1)
      have hsum_eq :
          (∑ᶠ t, ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m (-1) t) =
          (∑ᶠ t, ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m (-1) t) :=
        hmid1.symm.trans hmid2
      have hsc_sum :
          c • τ₀₁ l m +
            (∑ᶠ t, if ¬ IsLeadTau t then ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m (-1) t else 0) =
          c • τ₀₂ l m +
            (∑ᶠ t, if ¬ IsLeadTau t then ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m (-1) t else 0) := by
        rw [← hlead_eval τ₀₁ v₁ hv₁0, ← hlead_eval τ₀₂ v₂ hv₂0]
        calc _ = ∑ᶠ t, ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m (-1) t := by
                rw [hsplit_finsum IsLeadTau _ hfin1]
                congr 1 <;> exact finsum_congr fun t => by split_ifs <;> rfl
          _ = ∑ᶠ t, ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m (-1) t := hsum_eq
          _ = _ := by
                rw [hsplit_finsum IsLeadTau _ hfin2]
                congr 1 <;> exact finsum_congr fun t => by split_ifs <;> rfl
      have htail_eq :
          (∑ᶠ t, if ¬ IsLeadTau t then ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₁ v₁ l m (-1) t else 0) =
          (∑ᶠ t, if ¬ IsLeadTau t then ordinaryRawTerm bulkDegree char b deg B₁ cor₁ τ₀₂ v₂ l m (-1) t else 0) := by
        refine finsum_congr fun t => ?_
        by_cases hL : IsLeadTau t
        · simp [hL]
        · simp [hL, hnonlead t hL]
      rw [htail_eq] at hsc_sum
      have hsc : c • τ₀₁ l m = c • τ₀₂ l m := add_right_cancel hsc_sum
      have hinv := congrArg (fun x => c⁻¹ • x) hsc
      simpa only [inv_smul_smul₀ hc] using hinv
    exact ⟨hτ_eq, hv_eq⟩
  exact ⟨funext fun l => funext fun m => (hmain (l, m)).1,
    funext fun l => funext fun m => (hmain (l, m)).2⟩

/-- Uniqueness of normalized stationary factors `(τ, v)` for `DivisorShiftedFourierSolutionValue`:
when the shift `h` is nilpotent, `pairing 0 = 0`, the leading regular value at `(0, 0), 0` is a
nonzero scalar multiple of `1`, and both pairs vanish at negative integer exponents and repeated
odd bulk variables, the output determines `(τ, v)` uniquely. -/
@[blueprint "divisor_shifted_fourier_solution_value_unique"]
theorem divisorShiftedFourierSolutionValue_unique
    (Y : SmoothProjectiveComplexVariety)
    {J : Type} [LinearOrder J] (bulkDegree : J → ℤ)
    (h : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (hNil : IsNilpotent h)
    (pairing : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hpair0 : pairing 0 = 0)
    (c : ℂ) (hc : c ≠ 0)
    (N : ℕ) (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hdeg : ∀ a, ∃ x, b a = DirectSum.of _ (deg a) x)
    {τ₁ τ₂ : (effectiveNumericalCurveClasses Y.structureMap × ℤ) → (J →₀ ℕ) →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    {v₁ v₂ : (effectiveNumericalCurveClasses Y.structureMap × ℤ) → (J →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    (out : (effectiveNumericalCurveClasses Y.structureMap × ℤ) → (J →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hv₁0 : v₁ (0, 0) 0 = Polynomial.C (c • (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
    (hv₂0 : v₂ (0, 0) 0 = Polynomial.C (c • (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
    (hsupp₁ : ∀ x m, x.2 < 0 ∨ (∃ j, Odd (bulkDegree j) ∧ 1 < m j) →
      τ₁ x m = 0 ∧ v₁ x m = 0)
    (hsupp₂ : ∀ x m, x.2 < 0 ∨ (∃ j, Odd (bulkDegree j) ∧ 1 < m j) →
      τ₂ x m = 0 ∧ v₂ x m = 0)
    (hsol₁ : DivisorShiftedFourierSolutionValue Y bulkDegree (fun d => (d, 0)) h pairing τ₁ v₁ out)
    (hsol₂ : DivisorShiftedFourierSolutionValue Y bulkDegree (fun d => (d, 0)) h pairing τ₂ v₂ out) :
    τ₁ = τ₂ ∧ v₁ = v₂ := by
  let S := (effectiveNumericalCurveClasses Y.structureMap × ℤ) × (J →₀ ℕ)
  simp only [divisorShiftedFourierSolutionValue_def] at hsol₁ hsol₂
  obtain ⟨hτ₁0, mid₁, hord₁, hconv₁⟩ := hsol₁
  obtain ⟨hτ₂0, mid₂, hord₂, hconv₂⟩ := hsol₂
  have hmid_eq : mid₁ = mid₂ := by
    have hcur := nilpotent_exp_convolution_unique h hNil
      (fun (lm : S) p => mid₁ lm.1 lm.2 p) (fun (lm : S) p => mid₂ lm.1 lm.2 p)
      (fun (lm : S) p => out lm.1 lm.2 p)
      (fun (lm : S) p => (hconv₁ lm.1 lm.2 p).2) (fun (lm : S) p => (hconv₂ lm.1 lm.2 p).2)
    funext l m p
    exact congrArg (fun f => f (l, m) p) hcur
  subst hmid_eq
  have hτ₀₁0 : (fun l m => if l = 0 ∧ m = 0 then τ₁ l m - h else τ₁ l m) (0, 0) 0 = 0 := by
    have h0L : ((0 : effectiveNumericalCurveClasses Y.structureMap), (0 : ℤ)) = 0 := rfl
    dsimp only
    rw [h0L, ite_eq_left ⟨rfl, rfl⟩, hτ₁0, sub_self]
  have hτ₀₂0 : (fun l m => if l = 0 ∧ m = 0 then τ₂ l m - h else τ₂ l m) (0, 0) 0 = 0 := by
    have h0L : ((0 : effectiveNumericalCurveClasses Y.structureMap), (0 : ℤ)) = 0 := rfl
    dsimp only
    rw [h0L, ite_eq_left ⟨rfl, rfl⟩, hτ₂0, sub_self]
  have hsupp₀₁ : ∀ x m, x.2 < 0 ∨ (∃ j, Odd (bulkDegree j) ∧ 1 < m j) →
      (fun l m => if l = 0 ∧ m = 0 then τ₁ l m - h else τ₁ l m) x m = 0 ∧ v₁ x m = 0 := by
    intro x m hx
    refine ⟨?_, (hsupp₁ x m hx).2⟩
    dsimp only
    split_ifs with h0
    · rw [h0.1, h0.2, hτ₁0, sub_self]
    · exact (hsupp₁ x m hx).1
  have hsupp₀₂ : ∀ x m, x.2 < 0 ∨ (∃ j, Odd (bulkDegree j) ∧ 1 < m j) →
      (fun l m => if l = 0 ∧ m = 0 then τ₂ l m - h else τ₂ l m) x m = 0 ∧ v₂ x m = 0 := by
    intro x m hx
    refine ⟨?_, (hsupp₂ x m hx).2⟩
    dsimp only
    split_ifs with h0
    · rw [h0.1, h0.2, hτ₂0, sub_self]
    · exact (hsupp₂ x m hx).1
  have hchar0 : Complex.exp (pairing 0) = 1 := by simp [hpair0]
  obtain ⟨hτ₀_eq, hv_eq⟩ := ordinaryFourierSolutionValue_unique Y bulkDegree
    (fun d => Complex.exp (pairing d)) hchar0 c hc N b deg hdeg mid₁
    hτ₀₁0 hτ₀₂0 hv₁0 hv₂0 hsupp₀₁ hsupp₀₂
    (by convert hord₁) (by convert hord₂)
  refine ⟨?_, hv_eq⟩
  funext l m
  by_cases h0 : l = 0 ∧ m = 0
  · rw [h0.1, h0.2, hτ₁0, hτ₂0]
  · have hlm := congrArg (fun f => f l m) hτ₀_eq
    simpa only [ite_eq_right h0] using hlm

end HodgeAtoms
