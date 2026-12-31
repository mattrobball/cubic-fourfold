module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.effective_stable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.dimension_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_ample_energy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.finite_ample_energy_sublevel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Order.Module

public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- For a fixed effective numerical class `a`, the integral homology classes represented
by genus-zero stable maps whose numerical class is one summand of an effective splitting
`b + c = a` form a finite set: the summands `b` have ample energy at most that of `a`, so
there are finitely many of them, and each fibre is finite. -/
private theorem finiteRepresentedOverSplittings
    (Y : SmoothProjectiveComplexVariety)
    (a : effectiveNumericalCurveClasses Y.structureMap) :
    (⋃ b ∈ {b : effectiveNumericalCurveClasses Y.structureMap | ∃ c, b + c = a},
      representedStableMapHomologyClasses Y.over b).Finite := by
  have hP := smoothProjectiveComplexVariety_isGrothendieckProjective Y
  letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  letI : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) := hP
  obtain ⟨A, hA⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  have henergy_nonneg : ∀ d : effectiveNumericalCurveClasses Y.structureMap,
      0 ≤ energyOnEffectiveNumericalClasses Y.structureMap A d := by
    intro d
    by_cases hd : d = 0
    · simp [hd]
    · exact le_of_lt (positiveEnergyOnEffectiveNumericalClasses Y A hP hA d hd)
  have hsplit_fin :
      {b : effectiveNumericalCurveClasses Y.structureMap | ∃ c, b + c = a}.Finite := by
    refine (finite_ampleEnergy_sublevel Y hP A hA
      (energyOnEffectiveNumericalClasses Y.structureMap A a)).subset ?_
    intro b hb
    obtain ⟨c, hc⟩ := hb
    show energyOnEffectiveNumericalClasses Y.structureMap A b ≤
      energyOnEffectiveNumericalClasses Y.structureMap A a
    have h : energyOnEffectiveNumericalClasses Y.structureMap A (b + c) =
        energyOnEffectiveNumericalClasses Y.structureMap A a := by rw [hc]
    rw [map_add] at h
    have hc0 := henergy_nonneg c
    linarith
  exact hsplit_fin.biUnion (fun b _ => representedStableMapHomologyClasses_finite Y b)

/-- The genus-zero topological recursion relation for descendant invariants of fixed homology
class. Let `Y` be a smooth connected projective complex variety of dimension `N`, `β` a curve
class, and take homogeneous insertions `ψ^{k+1} a, ψ^l b, ψ^m c, ψ^{p_1} γ_1, …, ψ^{p_s} γ_s`.
For a homogeneous basis `T_e` of `H = H^*(Y(ℂ), ℚ)` and its left Poincaré dual family `T^e`
(`∫ T^e ∪ T_f = δ_{ef}`), the correlator equals the sum over splittings `β = β₁ + β₂` and subsets
`I ⊆ {1, …, s}` (with complement `J`) of
`ε(I) ⟨ψ^k a, γ_I, T_e⟩_{β₁} ⟨T^e, ψ^l b, ψ^m c, γ_J⟩_{β₂}`, summed over `e`, where `γ_I` and
`γ_J` keep their original order and `ε(I)` is the Koszul sign of moving the classes `γ_i`,
`i ∈ I`, in front of `b`, `c` and the `γ_j`, `j ∈ J`, `j < i`. Only finitely many `β₁` contribute. -/
@[blueprint "gw_genus_zero_trr"]
theorem genusZeroTRR
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ) (k l m : ℕ) (p : Fin s → ℕ)
    (da db dc : ℕ) (d : Fin s → ℕ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    let C := fun (n : ℕ) (pw : Fin n → ℕ) (β' : AlgebraicTopology.Singular.IntegralSingularHomology
        2 (ComplexPoint Y.over)) (x : Fin n → ⨁ r : ℕ, H r) =>
      (descendantCorrelators Y n pw).1 β' x
    ∀ (a : H da) (b : H db) (c : H dc) (γ : (i : Fin s) → H (d i))
      {ι : Type} [Fintype ι] [DecidableEq ι] (T : Module.Basis ι ℚ (⨁ r : ℕ, H r)) (Tdual : ι → ⨁ r : ℕ, H r),
      (∀ e, ∃ r, ∃ x : H r, T e = DirectSum.of H r x) →
      (∀ e f, integral (Tdual e * T f) = if e = f then 1 else 0) →
      let γH : Fin s → ⨁ r : ℕ, H r := fun i => DirectSum.of H (d i) (γ i)
      let term := fun (β₁ : AlgebraicTopology.Singular.IntegralSingularHomology
          2 (ComplexPoint Y.over)) =>
        ∑ I : Finset (Fin s),
          let J := Iᶜ
          let eI := I.orderEmbOfFin rfl
          let eJ := J.orderEmbOfFin rfl
          let sign : ℚ := (-1 : ℚ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ J.filter (· < i), d j))
          ∑ e : ι, sign *
            C (I.card + 2)
              (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0) β₁
              (Fin.snoc (α := fun _ => ⨁ r : ℕ, H r)
                (Fin.cons (DirectSum.of H da a) (fun t => γH (eI t))) (T e)) *
            C (J.card + 3)
              (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t))))) (β - β₁)
              (Fin.cons (Tdual e) (Fin.cons (DirectSum.of H db b)
                (Fin.cons (DirectSum.of H dc c) (fun t => γH (eJ t)))))
      (Function.support term).Finite ∧
        C (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β
            (Fin.cons (DirectSum.of H da a) (Fin.cons (DirectSum.of H db b)
              (Fin.cons (DirectSum.of H dc c) γH))) =
          ∑ᶠ β₁, term β₁ := by
  intro TY H N eQ integral C a b c γ ι _F _D T Tdual hT hdual γH term
  classical
  have hP := smoothProjectiveComplexVariety_isGrothendieckProjective Y
  letI : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  letI : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) := hP
  obtain ⟨A, hA⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  let ω : Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.AmpleRealDivisorClass Y.scheme :=
    { count := 1
      count_pos := Nat.one_pos
      lineBundle := fun _ => A
      lineBundle_ample := fun _ => hA
      coefficient := fun _ => 1
      coefficient_pos := fun _ => zero_lt_one }
  have hsplit : ∀ X Y Z : ℚ, X * Y * Z ≠ 0 → Y ≠ 0 ∧ Z ≠ 0 := by
    intro X Y Z h
    rw [mul_ne_zero_iff, mul_ne_zero_iff] at h
    exact ⟨h.1.2, h.2⟩
  have hboth : ∀ β₁, term β₁ ≠ 0 →
      β₁ ∈ projectiveEffectiveCurveHomology Y.over ∧
        β - β₁ ∈ projectiveEffectiveCurveHomology Y.over := by
    intro β₁ hβ₁
    obtain ⟨I, -, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ₁
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
    obtain ⟨h1ne, h2ne⟩ := hsplit _ _ _ he
    constructor
    · obtain ⟨F1⟩ := exists_stableMap_of_correlator_ne_zero Y _ _ β₁ _ h1ne
      exact stableMap_mem_projectiveEffectiveCurveHomology Y F1
    · obtain ⟨F2⟩ := exists_stableMap_of_correlator_ne_zero Y _ _ (β - β₁) _ h2ne
      exact stableMap_mem_projectiveEffectiveCurveHomology Y F2
  by_cases hβ : β ∈ projectiveEffectiveCurveHomology Y.over
  · let D := {δ | δ ∈ projectiveEffectiveCurveHomology Y.over ∧
        β - δ ∈ projectiveEffectiveCurveHomology Y.over}
    have hfin : D.Finite := by
      refine Set.Finite.subset (Set.Finite.image Subtype.val
        (homologicalAmpleEnergy_finite_sublevel Y ω (homologicalAmpleEnergy Y ω ⟨β, hβ⟩ + 1))) ?_
      rintro β₁ ⟨h1, h2⟩
      have heq : (⟨β, hβ⟩ : ↥(projectiveEffectiveCurveHomology Y.over)) =
          ⟨β₁, h1⟩ + ⟨β - β₁, h2⟩ :=
        Subtype.ext (add_sub_cancel β₁ β).symm
      have hE : homologicalAmpleEnergy Y ω ⟨β, hβ⟩ =
          homologicalAmpleEnergy Y ω ⟨β₁, h1⟩ + homologicalAmpleEnergy Y ω ⟨β - β₁, h2⟩ := by
        rw [heq, map_add]
      have hnn := homologicalAmpleEnergy_nonneg Y ω ⟨β - β₁, h2⟩
      refine ⟨⟨β₁, h1⟩, ?_, rfl⟩
      show homologicalAmpleEnergy Y ω ⟨β₁, h1⟩ < homologicalAmpleEnergy Y ω ⟨β, hβ⟩ + 1
      linarith
    have hsub : Function.support term ⊆ D := fun δ h => hboth δ h
    refine ⟨hfin.subset hsub, ?_⟩
    by_cases hdeg : ((da + db + dc + ∑ i, d i : ℕ) : ℤ) =
        2 * descendantCycleDim Y (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β
    · have hD : ∀ δ, δ ∈ hfin.toFinset ↔ δ ∈ projectiveEffectiveCurveHomology Y.over ∧
          β - δ ∈ projectiveEffectiveCurveHomology Y.over := fun δ => hfin.mem_toFinset
      rw [finsum_eq_sum_of_support_subset term (s := hfin.toFinset)
        (fun δ h => hfin.mem_toFinset.mpr (hsub h))]
      refine (genusZeroTRR_effective_stable Y β s k l m p da db dc d hβ hdeg
        hfin.toFinset hD a b c γ T Tdual hT hdual).trans ?_
      apply Finset.sum_congr rfl
      intro δ _
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro I hI hi
      simp only [Finset.mem_filter, hI, true_and, not_or, not_not, not_le] at hi
      obtain ⟨rfl, hcard⟩ := hi
      apply Finset.sum_eq_zero
      intro e _
      dsimp only
      erw [descendantCorrelators_one_eq_zero_of_unstable_degree_zero Y _ hcard, mul_zero, zero_mul]
    · have hγ : ∀ i, ∃ z : H (d i), γH i = DirectSum.of H (d i) z := fun i => ⟨γ i, rfl⟩
      have hL : C (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β
          (Fin.cons (DirectSum.of H da a) (Fin.cons (DirectSum.of H db b)
            (Fin.cons (DirectSum.of H dc c) γH))) = 0 := by
        by_contra hn
        have hh := descendantCorrelators_one_degree_sum Y (s + 3)
          (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β _ _
          (homogeneous_fin_cons (homogeneous_fin_cons (homogeneous_fin_cons (H := H) hγ c) b) a) hn
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hh
        exact hdeg (by omega)
      have hz : ∀ δ, term δ = 0 := by
        intro δ
        by_contra hne
        obtain ⟨I, -, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
        obtain ⟨h1, h2⟩ := hsplit _ _ _ he
        have hh := trr_split_nonzero_degree Y β s k l m p da db dc d a b c γ T Tdual hT hdual δ I e h1 h2
        rw [trr_descendantCycleDim_add Y β δ s k l m p I] at hh
        exact hdeg (by omega)
      rw [hL]
      simp [hz]
  · have hz : ∀ δ, term δ = 0 := by
      intro δ
      by_contra hn
      obtain ⟨h1,h2⟩ := hboth δ hn
      apply hβ
      simpa using AddSubmonoid.add_mem (projectiveEffectiveCurveHomology Y.over) h1 h2
    have hL : C (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β
          (Fin.cons (DirectSum.of H da a) (Fin.cons (DirectSum.of H db b)
            (Fin.cons (DirectSum.of H dc c) γH))) = 0 :=
      descendantCorrelators_one_eq_zero_of_not_mem_projectiveEffective Y _ _ β hβ _
    have hempty : Function.support term = ∅ := by
      ext δ
      simp [Function.mem_support, hz]
    refine ⟨hempty.symm ▸ Set.finite_empty, ?_⟩
    rw [hL]
    simp [hz]

end HodgeAtoms
