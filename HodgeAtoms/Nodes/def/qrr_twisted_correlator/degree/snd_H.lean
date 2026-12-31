module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree.api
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
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.snd

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses numericalTangentFirstChernDegree)

/-- The degree of the numerical twisted correlator: a nonzero coefficient of `λ⁻ᵖ` in the
numerical twisted correlator on insertions of homogeneous degrees `e` occurs only when
`∑ e + 2 ∑ k + 2 p = 2 (dim F - 3 + m) + novikovDegree F d`. -/
theorem qrrTwistedCorrelator_snd_coeff_eq_zero_of_degree_ne
    (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (m : ℕ)
    (d : effectiveNumericalCurveClasses F.structureMap)
    (k : Fin m → ℕ) (e : Fin m → ℕ)
    (a : Fin m → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (hdeg : ∀ i, a i ∈ DirectSum.summand ℂ
      (fun n => (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n) (e i))
    (p : ℕ)
    (h : (∑ i, (e i : ℤ)) + 2 * (∑ i, (k i : ℤ)) + 2 * (p : ℤ) ≠
      2 * (((Smooth.exists_smoothOfRelativeDimension F.structureMap).choose : ℤ) - 3 + (m : ℤ)) +
        QRR.novikovDegree F d) :
    ((qrrTwistedCorrelator F W hW V m k).2 d a).coeff p = 0 := by
  classical
  rw [qrrTwistedCorrelator_snd_apply_eq_sum F hW V m d a k]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hβmem : β ∈ representedStableMapHomologyClasses F.over d :=
    (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite F d)).mp hβ
  -- degree relation for this β
  have h2 : 2 * Stack.gwVirtualDimension F m β =
      2 * (((Smooth.exists_smoothOfRelativeDimension F.structureMap).choose : ℤ) - 3 + (m : ℤ)) +
        QRR.novikovDegree F d := by
    let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
    have hsm : SmoothOfRelativeDimension hd.choose F.structureMap := hd.choose_spec
    letI : SmoothOfRelativeDimension hd.choose F.structureMap := hsm
    letI : SmoothOfRelativeDimension hd.choose F.over.hom := hsm
    letI : SmoothOfRelativeDimension hd.choose (F.over.left ↘ Spec (.of ℂ)) := hsm
    letI : IsProper (F.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper F.over.hom)
    letI : IsProper F.over.hom := inferInstanceAs (IsProper F.structureMap)
    rw [Stack.gwVirtualDimension_eq F hd.choose m β]
    rw [tangentFirstChern_eq_numerical_of_represented F hd.choose d β hβmem]
    have hnv := novikovDegree_eq_two_mul_numericalTangentFirstChernDegree F d
    -- hnv : novikovDegree = 2 * @numericalTangentFirstChernDegree ... hd.choose ...
    rw [hnv]
    ring
  refine qrrTwistedCorrelator_fst_coeff_eq_zero_of_degree_ne F hW V m k β e a hdeg p ?_
  intro hcontra
  apply h
  rw [hcontra]
  omega

end HodgeAtoms
