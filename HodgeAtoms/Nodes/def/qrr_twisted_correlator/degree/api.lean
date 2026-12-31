module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.numerical_correlator_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import all HodgeAtoms.Nodes.«def».qrr_twisted_correlator
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
import all HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

/-- The total mixed Kronecker pairing of a homogeneous class is the mixed Kronecker pairing of that
homogeneous component against the homology component of the same degree. -/
theorem totalMixedKroneckerPairing_lof (K : Type) [CommRing K] [Algebra ℚ K] (T : TopCat.{0})
    (n : ℕ) (x : T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (z : ⨁ j : ℕ, ↥(Homology ℚ T j)) :
    totalMixedKroneckerPairing K T
        (DirectSum.lof K ℕ (fun j => ↥(T.singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) j)) n x) z =
      mixedKroneckerPairing K T n x
        (DirectSum.component ℚ ℕ (fun j => ↥(Homology ℚ T j)) n z) := by
  unfold totalMixedKroneckerPairing
  rw [DirectSum.toModule_lof]
  rfl

/-- The total mixed Kronecker pairing of a class against a homogeneous homology class is the mixed
Kronecker pairing of the homogeneous cohomology component against it. -/
theorem totalMixedKroneckerPairing_lof_snd (K : Type) [CommRing K] [Algebra ℚ K] (T : TopCat.{0})
    (n : ℕ) (c : ↥(Homology ℚ T n))
    (u : ⨁ j : ℕ, ↥(T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) j)) :
    totalMixedKroneckerPairing K T u
        (DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ T j)) n c) =
      mixedKroneckerPairing K T n
        (DirectSum.component K ℕ (fun j => ↥(T.singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) j)) n u) c := by
  classical
  induction u using DirectSum.induction_on with
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    simp
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, hx, hy, map_add (DirectSum.component K ℕ
      (fun j => ↥(T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) j)) n),
      map_add (mixedKroneckerPairing K T n), LinearMap.add_apply]
  | of j x =>
    rw [← DirectSum.lof_eq_of K, totalMixedKroneckerPairing_lof, DirectSum.component.of,
      DirectSum.component.of]
    by_cases hjn : n = j
    · subst hjn
      simp
    · simp [hjn, Ne.symm hjn]

/-- The degree of the fixed-class twisted correlator: a nonzero coefficient of `λ⁻ᵖ` in the
fixed-class twisted correlator at a homology class `β` of genus-zero virtual dimension `D`, on
insertions `a` of homogeneous degrees `e`, occurs only when `∑ e + 2 ∑ b + 2 p = 2 D`. -/
theorem qrrTwistedCorrelator_fst_coeff_eq_zero_of_degree_ne
    (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (m : ℕ) (b : Fin m → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (e : Fin m → ℕ)
    (a : Fin m → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (hdeg : ∀ i, a i ∈ DirectSum.summand ℂ
      (fun n => (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n) (e i))
    (p : ℕ)
    (h : (∑ i, (e i : ℤ)) + 2 * (∑ i, (b i : ℤ)) + 2 * (p : ℤ) ≠
      2 * Stack.gwVirtualDimension F m β) :
    ((qrrTwistedCorrelator F W hW V m b).1 β a).coeff p = 0 := by
  classical
  have ha : a = fun i => DirectSum.of _ (e i)
      ((DirectSum.component ℂ ℕ (fun n => (TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) (e i)) (a i)) := by
    funext i
    obtain ⟨x, hx⟩ := DirectSum.mem_summand.mp (hdeg i)
    rw [← hx]
    simp only [← DirectSum.lof_eq_of ℂ]
    simp only [DirectSum.component.lof_self]

  have hFnProps := schemePower_projective_integral F m
  let _ : AlgebraicGeometry.IsIntegral (schemePower F.over m).left := hFnProps.1
  let _ : IsLocallyNoetherian (schemePower F.over m).left := hFnProps.2.1
  let _ : IsProjective (schemePower F.over m).hom := hFnProps.2.2.1
  let _ : (schemePower F.over m).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over m).hom⟩
  let _ : LocallyOfFiniteType ((schemePower F.over m).left ↘ Spec (CommRingCat.of ℂ)) :=
    hFnProps.2.2.2.1
  have hval : (qrrTwistedCorrelator F W hW V m b).1 β a =
      ((∑ j ∈ Finset.range ((Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ)).toNat + 1),
        (Polynomial.monomial j).comp
          ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over m)
            (Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ) - (j : ℤ))
            (qrrTwistedEvaluationCycle F W hW V m β b j))).comp
            (totalMixedKroneckerPairing ℂ
              (TopCat.of (ComplexPoint (schemePower F.over m)))))).compMultilinearMap
          (externalCupProduct ℂ m (Stack.schemePowerProjTop F.over m))) a := by
    rfl
  rw [hval]
  have hsplit : ((∑ j ∈ Finset.range ((Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ)).toNat + 1),
        (Polynomial.monomial j).comp
          ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over m)
            (Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ) - (j : ℤ))
            (qrrTwistedEvaluationCycle F W hW V m β b j))).comp
            (totalMixedKroneckerPairing ℂ
              (TopCat.of (ComplexPoint (schemePower F.over m)))))).compMultilinearMap
          (externalCupProduct ℂ m (Stack.schemePowerProjTop F.over m))) a =
      ∑ j ∈ Finset.range ((Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ)).toNat + 1),
        (Polynomial.monomial j).comp
          ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over m)
            (Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ) - (j : ℤ))
            (qrrTwistedEvaluationCycle F W hW V m β b j))).comp
            (totalMixedKroneckerPairing ℂ
              (TopCat.of (ComplexPoint (schemePower F.over m)))))
          (externalCupProduct ℂ m (Stack.schemePowerProjTop F.over m) a) := by
    change (∑ j ∈ Finset.range ((Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ)).toNat + 1),
      (Polynomial.monomial j).comp
        ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over m)
          (Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ) - (j : ℤ))
          (qrrTwistedEvaluationCycle F W hW V m β b j))).comp
          (totalMixedKroneckerPairing ℂ
            (TopCat.of (ComplexPoint (schemePower F.over m))))))
      (externalCupProduct ℂ m (Stack.schemePowerProjTop F.over m) a) = _
    rw [LinearMap.sum_apply]
  rw [hsplit, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [LinearMap.comp_apply, Polynomial.coeff_monomial_apply]
  split_ifs with hjp
  · subst hjp
    set z := qrrTwistedEvaluationCycle F W hW V m β b j with hz
    have htrans : ∀ (mm m' : ℤ) (h : mm = m')
        (w : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower F.over m).left mm))
        (g : ∀ t : ℤ, TensorProduct ℤ ℚ
          (TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower F.over m).left t) →ₗ[ℚ]
          ⨁ (n : ℕ), ↥(Homology ℚ (TopCat.of (ComplexPoint (schemePower F.over m))) n)),
        g mm w = g m' (h ▸ w) := by
      intro mm m' h w g
      cases h
      rfl
    by_cases hkneg : Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ) - (j : ℤ) < 0
    · obtain ⟨r, hr⟩ := Int.eq_negSucc_of_lt_zero hkneg
      rw [htrans (Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ) - (j : ℤ)) (Int.negSucc r) hr z
        (projectiveCycleClassTotal (schemePower F.over m))]
      rw [(projectiveCycleClassTotal_apply (schemePower F.over m)).2 r (hr ▸ z)]
      simp
    · have hk0 : 0 ≤ Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ) - (j : ℤ) :=
        le_of_not_gt hkneg
      obtain ⟨nn, hnn⟩ := Int.eq_ofNat_of_zero_le hk0
      have hnn' : Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ) - (j : ℤ) = Int.ofNat nn := by
        rw [← Int.ofNat_eq_natCast]
        exact hnn
      rw [htrans (Stack.gwVirtualDimension F m β - ∑ i, (b i : ℤ) - (j : ℤ)) (Int.ofNat nn) hnn' z
        (projectiveCycleClassTotal (schemePower F.over m))]
      have h1 : projectiveCycleClassTotal (schemePower F.over m) (Int.ofNat nn) (hnn' ▸ z) =
          DirectSum.lof ℚ ℕ (fun i =>
            ↥(Homology ℚ (TopCat.of (ComplexPoint (schemePower F.over m))) i))
            (2 * nn)
            (projectiveCycleClass (schemePower F.over m) (Int.ofNat nn) (hnn' ▸ z)) :=
        (projectiveCycleClassTotal_apply (schemePower F.over m)).1 nn (hnn' ▸ z)
      rw [h1, LinearMap.comp_apply, LinearMap.applyₗ'_apply_apply,
        totalMixedKroneckerPairing_lof_snd]
      -- now the pairing is `mixedKroneckerPairing ℂ (2 nn) (component (2 nn) cup) (cl)`
      have hcomp : DirectSum.component ℂ ℕ
          (fun r => (TopCat.of (ComplexPoint (schemePower F.over m))).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) (2 * nn)
          (externalCupProduct ℂ m (Stack.schemePowerProjTop F.over m) a) = 0 := by
        rw [ha]
        refine externalCupProduct_component_eq_zero ℂ m
          (Stack.schemePowerProjTop F.over m) e (fun i => (DirectSum.component ℂ ℕ (fun n =>
            (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) n) (e i)) (a i)) (2 * nn) ?_
        intro heq
        exfalso
        have h2 : 2 * (nn : ℤ) = ∑ i, (e i : ℤ) := by exact_mod_cast heq
        omega
      rw [hcomp]
      simp
  · rfl

end HodgeAtoms
