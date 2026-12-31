module

public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cohomology_multilinear_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.numerical_pairing_represented
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.coefficient_change_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_span
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Data.Rat.BigOperators

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped DirectSum Manifold ContDiff

namespace HodgeAtoms

/-- The divisor equation for the ordinary descendant correlator identified by
`OrdinaryFundamentalSolutionInputs`: in the stable range (`d ≠ 0` or `2 ≤ xs.length`),
inserting a degree-two class `ξ` at the front multiplies the correlator by the numerical
pairing `(ξ · d)` and adds the correction lowering a positive cotangent power at the last
mark by one while multiplying the last insertion by `ξ`. -/
theorem ordinaryCor_divisor
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
    (ξ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hst : d ≠ 0 ∨ 2 ≤ xs.length)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    cor d k (DirectSum.of _ 2 ξ :: xs) y =
      (Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2) ξ d.1 *
        cor d k xs y +
      (if k = 0 then 0 else cor d (k - 1) xs (DirectSum.of _ 2 ξ * y)) := by
  classical
  have : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  have : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  have : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  let Ddim := TopologicalSpace.dim Y.over.left
  let T : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let Hq := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  let change : Hq →+ H := DirectSum.map (rationalToComplexCohomology T)
  let numPair := Classical.choose (numericalPairing Y.over Ddim).2
  let n := xs.length
  let b : ℕ → Fin (n + 1) → ℕ := fun m => Fin.snoc (α := fun _ => ℕ) (fun _ : Fin n => 0) m
  have hbcons : ∀ m,
      Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (n + 1) => 0) m =
        Fin.cons (α := fun _ => ℕ) 0 (b m) := by
    intro m
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
    · rw [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun r => ?_) j
      · have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
        rw [hlast, Fin.snoc_last, show b m (Fin.last n) = m from Fin.snoc_last _ _]
      · have hcast : r.castSucc.succ = r.succ.castSucc := rfl
        rw [hcast, Fin.snoc_castSucc, show b m r.castSucc = 0 from Fin.snoc_castSucc _ _ _]
  have hstab : ∀ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
      β ≠ 0 ∨ 3 ≤ n + 1 := by
    intro β hβ
    rcases hst with hd | hn
    · exact Or.inl (represented_homology_ne_zero_of_ne_zero Y d β
        ((Set.Finite.mem_toFinset _).mp hβ) hd)
    · exact Or.inr (by omega)
  have hsnoc_cons : ∀ (x : H),
      Fin.snoc (α := fun _ => H) (Fin.cons (α := fun _ => H) x xs.get) y =
        Fin.cons (α := fun _ => H) x (Fin.snoc (α := fun _ => H) xs.get y) := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc, Fin.cons_zero]
    · rw [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun r => ?_) j
      · have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
        rw [hlast, Fin.snoc_last, Fin.snoc_last]
      · have hcast : r.castSucc.succ = r.succ.castSucc := rfl
        rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
  -- Step 1: prove the identity when `ξ` is the image of a rational class `D ∈ H²(Y(ℂ), ℚ)`.
  have hrat_ξ : ∀ D : ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2),
      let ξD := rationalToComplexCohomology T 2 D
      cor d k (DirectSum.of _ 2 ξD :: xs) y =
        numPair ξD d.1 * cor d k xs y +
        (if k = 0 then 0 else cor d (k - 1) xs (DirectSum.of _ 2 ξD * y)) := by
    intro D ξD
    let X : H := DirectSum.of _ 2 ξD
    let Xq : Hq := DirectSum.of _ 2 D
    have hXeq : change Xq = X := DirectSum.map_of (rationalToComplexCohomology T) 2 D
    let L : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) => H) ℂ :=
      (complexDescendantCorrelator Y (n + 2)
        (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (n + 1) => 0) k) d).curryLeft X
    let R1 : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) => H) ℂ :=
      numPair ξD d.1 • complexDescendantCorrelator Y (n + 1) (b k) d
    let R2 : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) => H) ℂ :=
      if k = 0 then 0
      else (complexDescendantCorrelator Y (n + 1) (b (k - 1)) d).compLinearMap
        (Fin.snoc (α := fun _ : Fin (n + 1) => H →ₗ[ℂ] H)
          (fun _ : Fin n => LinearMap.id) (LinearMap.mulLeft ℂ X))
    have hcons_rat : ∀ w : Fin (n + 1) → Hq,
        Fin.cons (α := fun _ => H) X (change ∘ w) =
          change ∘ Fin.cons (α := fun _ => Hq) Xq w := by
      intro w
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, Function.comp_apply]
        exact hXeq.symm
      · simp only [Fin.cons_succ, Function.comp_apply]
    have hupd_rat : ∀ w : Fin (n + 1) → Hq,
        (fun i : Fin (n + 1) =>
          (Fin.snoc (α := fun _ : Fin (n + 1) => H →ₗ[ℂ] H)
            (fun _ : Fin n => LinearMap.id) (LinearMap.mulLeft ℂ X)) i ((change ∘ w) i)) =
          change ∘ Function.update w (Fin.last n) (Xq * w (Fin.last n)) := by
      intro w
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, Function.comp_apply, LinearMap.mulLeft_apply,
          Function.update_self]
        rw [← hXeq, ← rationalToComplexMap_mul]
      · simp only [Fin.snoc_castSucc, Function.comp_apply, LinearMap.id_apply,
          Function.update_of_ne (Fin.castSucc_ne_last j)]
    have hkron_eq : ∀ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
        let βℚ : AlgebraicTopology.Singular.Homology ℚ T 2 :=
          (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
            (HodgeAtoms.IntegralKronecker.homologyComparison T 2 β)
        (((T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 D).hom
          βℚ : ℚ) : ℂ) = numPair ξD d.1 := by
      intro β hβ βℚ
      have hβ' : β ∈ representedStableMapHomologyClasses Y.over d :=
        (Set.Finite.mem_toFinset _).mp hβ
      have h1 : (((T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ)
            ℚ 2 D).hom βℚ : ℚ) : ℂ) = mixedKroneckerPairing ℂ T 2 ξD βℚ := by
        rw [← eq_ratCast (algebraMap ℚ ℂ)]
        exact (ChernPairing.changeQC_mixedKronecker T 2 D βℚ).symm
      rw [h1, mixedKroneckerPairing_apply]
      have hcomp := rationalToKHomology_comp_general T 2
        (IntegralKronecker.homologyComparison T 2 β)
      change (T.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 ξD).hom
          ((rationalToKHomology ℂ T 2).hom βℚ) = numPair ξD d.1
      rw [hcomp]
      exact numericalPairing_represented_singularKronecker Y.over Ddim d ξD β hβ'
    have hLR : L = R1 + R2 := by
      apply ordinaryCohomology_multilinear_ext Y (n + 1)
      intro w
      have hL : L (change ∘ w) =
          ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
            (((descendantCorrelators Y (n + 2) (Fin.cons (α := fun _ => ℕ) 0 (b k))).1 β
              (Fin.cons (α := fun _ => Hq) Xq w) : ℚ) : ℂ) := by
        change complexDescendantCorrelator Y (n + 2)
            (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (n + 1) => 0) k) d
            (Fin.cons (α := fun _ => H) X (change ∘ w)) = _
        rw [hcons_rat, complexDescendantCorrelator_rational, hbcons k,
          descendantNumericalCorrelator_eq_sum, Rat.cast_sum]
      have hR1 : R1 (change ∘ w) =
          ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
            numPair ξD d.1 *
              (((descendantCorrelators Y (n + 1) (b k)).1 β w : ℚ) : ℂ) := by
        change numPair ξD d.1 *
            complexDescendantCorrelator Y (n + 1) (b k) d (change ∘ w) = _
        rw [complexDescendantCorrelator_rational, descendantNumericalCorrelator_eq_sum,
          Rat.cast_sum, Finset.mul_sum]
      have hR2 : R2 (change ∘ w) =
          ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
            (if k = 0 then (0 : ℂ) else
              (((descendantCorrelators Y (n + 1) (b (k - 1))).1 β
                (Function.update w (Fin.last n) (Xq * w (Fin.last n))) : ℚ) : ℂ)) := by
        by_cases hk : k = 0
        · simp [R2, hk]
        · simp only [R2, hk, ↓reduceIte, MultilinearMap.compLinearMap_apply]
          rw [hupd_rat, complexDescendantCorrelator_rational,
            descendantNumericalCorrelator_eq_sum, Rat.cast_sum]
      rw [add_apply, hL, hR1, hR2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro β hβ
      have hdiv := descendantDivisor Y (n + 1) β (hstab β hβ) (b k) D w
      dsimp only at hdiv
      rw [show Xq = DirectSum.of _ 2 D from rfl, hdiv, Rat.cast_add, Rat.cast_mul,
        hkron_eq β hβ]
      congr 1
      rw [Fin.sum_univ_castSucc]
      have hzero : (∑ j : Fin n,
          if b k j.castSucc = 0 then (0 : ℚ) else
            (descendantCorrelators Y (n + 1)
              (Function.update (b k) j.castSucc (b k j.castSucc - 1))).1 β
              (Function.update w j.castSucc (DirectSum.of _ 2 D * w j.castSucc))) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hj : b k j.castSucc = 0 := Fin.snoc_castSucc _ _ _
        simp [hj]
      rw [hzero, zero_add]
      have hlast : b k (Fin.last n) = k := Fin.snoc_last _ _
      rw [hlast]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have hupd : Function.update (b k) (Fin.last n) (k - 1) = b (k - 1) := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Function.update_self, b]
          · rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
            simp [b]
        rw [hupd]
    have hlistX : X :: xs = List.ofFn (Fin.cons (α := fun _ => H) X xs.get) := by
      rw [List.ofFn_cons, List.ofFn_get]
    have hLHS : cor d k (X :: xs) y = L (Fin.snoc xs.get y) := by
      rw [hlistX, ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k (n + 1)
          (Fin.cons (α := fun _ => H) X xs.get) y, hsnoc_cons X]
      rfl
    have hR1eval : R1 (Fin.snoc xs.get y) = numPair ξD d.1 * cor d k xs y := by
      change numPair ξD d.1 *
          complexDescendantCorrelator Y (n + 1) (b k) d (Fin.snoc xs.get y) = _
      conv_rhs => rw [← List.ofFn_get xs]
      rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k n xs.get y]
    have hR2eval : R2 (Fin.snoc xs.get y) =
        if k = 0 then 0 else cor d (k - 1) xs (X * y) := by
      by_cases hk : k = 0
      · simp [R2, hk]
      · simp only [R2, hk, ↓reduceIte, MultilinearMap.compLinearMap_apply]
        have hsnoc_arg : (fun i : Fin (n + 1) =>
            (Fin.snoc (α := fun _ : Fin (n + 1) => H →ₗ[ℂ] H)
              (fun _ : Fin n => LinearMap.id) (LinearMap.mulLeft ℂ X)) i
              (Fin.snoc (α := fun _ => H) xs.get y i)) =
            Fin.snoc (α := fun _ => H) xs.get (X * y) := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [n, Fin.snoc_last, LinearMap.mulLeft_apply]
          · simp [Fin.snoc_castSucc]
        rw [hsnoc_arg]
        conv_rhs => rw [← List.ofFn_get xs]
        exact (ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d (k - 1) n
          xs.get (X * y)).symm
    change cor d k (X :: xs) y = numPair ξD d.1 * cor d k xs y +
      (if k = 0 then 0 else cor d (k - 1) xs (X * y))
    rw [hLHS, hLR, add_apply, hR1eval, hR2eval]
  -- Step 2: extend from rational `D` to all `ξ ∈ H²(Y(ℂ), ℂ)` by `ℂ`-linearity.
  have htop := topological_duality Ddim Y.over
  have hinst := htop.1.1
  have : CompactSpace (ComplexPoint Y.over) := hinst.1
  have : T2Space (ComplexPoint Y.over) := hinst.2.2.1
  have : IsManifold 𝓘(ℂ, Fin Ddim → ℂ) ω (ComplexPoint Y.over) := hinst.2.2.2.2
  let : ChartedSpace (Fin (2 * Ddim) → ℝ) (ComplexPoint Y.over) :=
    complexChartRealCharts Ddim (ComplexPoint Y.over)
  have hspan : Submodule.span ℂ (Set.range (rationalToComplexCohomology T 2)) = ⊤ :=
    compactManifold_rationalToComplex_span_eq_top (2 * Ddim) (ComplexPoint Y.over) 2
  have hξmem : ξ ∈ Submodule.span ℂ (Set.range (rationalToComplexCohomology T 2)) := by
    rw [hspan]
    exact Submodule.mem_top
  change cor d k (DirectSum.of _ 2 ξ :: xs) y =
    numPair ξ d.1 * cor d k xs y +
    (if k = 0 then 0 else cor d (k - 1) xs (DirectSum.of _ 2 ξ * y))
  induction hξmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    exact hrat_ξ D
  | zero =>
    have h0of : DirectSum.of (fun r : ℕ => ↥(T.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 (0 : ↥(T.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)) = 0 :=
      map_zero (DirectSum.lof ℂ ℕ (fun r : ℕ => ↥(T.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2)
    have hcor0 : cor d k ((0 : H) :: xs) y = 0 := by
      have h := congrArg (fun f : Module.Dual ℂ H => f y)
        (ordinaryCor_smul_insert Y B cor hIn d k [] xs (0 : ℂ) (0 : H))
      simpa using h
    rw [h0of, hcor0, map_zero, AddMonoidHom.zero_apply, zero_mul, zero_add]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    have hofAdd : DirectSum.of (fun r : ℕ => ↥(T.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 (x₁ + x₂) =
        DirectSum.of _ 2 x₁ + DirectSum.of _ 2 x₂ :=
      map_add (DirectSum.lof ℂ ℕ (fun r : ℕ => ↥(T.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2) x₁ x₂
    have hcorAdd : cor d k ((DirectSum.of _ 2 x₁ + DirectSum.of _ 2 x₂) :: xs) y =
        cor d k (DirectSum.of _ 2 x₁ :: xs) y + cor d k (DirectSum.of _ 2 x₂ :: xs) y := by
      have h := congrArg (fun f : Module.Dual ℂ H => f y)
        (ordinaryCor_add_insert Y B cor hIn d k [] xs (DirectSum.of _ 2 x₁) (DirectSum.of _ 2 x₂))
      simpa using h
    rw [hofAdd, hcorAdd, ih₁, ih₂, map_add, AddMonoidHom.add_apply]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, add_zero]
      ring
    · simp only [hk, ↓reduceIte, add_mul, map_add]
      ring
  | smul c x _ ih =>
    have hofSmul : DirectSum.of (fun r : ℕ => ↥(T.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 (c • x) =
        c • DirectSum.of _ 2 x :=
      map_smul (DirectSum.lof ℂ ℕ (fun r : ℕ => ↥(T.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2) c x
    have hcorSmul : cor d k ((c • DirectSum.of _ 2 x) :: xs) y =
        c * cor d k (DirectSum.of _ 2 x :: xs) y := by
      have h := congrArg (fun f : Module.Dual ℂ H => f y)
        (ordinaryCor_smul_insert Y B cor hIn d k [] xs c (DirectSum.of _ 2 x))
      simpa using h
    rw [hofSmul, hcorSmul, ih, map_smul, AddMonoidHom.smul_apply, smul_eq_mul]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, add_zero]
      ring
    · simp only [hk, ↓reduceIte, smul_mul_assoc, map_smul, smul_eq_mul]
      ring

end HodgeAtoms
