module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_difference_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple.compact_integral_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import TauCeti.GroupTheory.Finiteness

public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Only finitely many effective integral homology curve classes lie over a fixed
effective numerical curve class. -/
@[blueprint "integral_to_numerical_finite_fiber"]
theorem integralToNumericalCurveClass_finite_fiber
    (Y : SmoothProjectiveComplexVariety)
    (ν : effectiveNumericalCurveClasses Y.structureMap) :
    {β : ↥(projectiveEffectiveCurveHomology Y.over) |
      integralToNumericalCurveClass Y.over β = ν.1}.Finite := by
  classical
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  haveI : SmoothOfRelativeDimension d Y.over.hom := hd
  haveI : T2Space (ComplexPoint Y.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice
          (AlgebraicGeometry.IsProjective.nonempty_presentation
            (f := Y.over.hom))) z w)
  haveI : CompactSpace (ComplexPoint Y.over) := proper_analytic_points_compact Y.over
  haveI hfin : Module.Finite ℤ
      (AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Y.over)) 2) :=
    compact_integral_homology_finite (d := d) (ComplexPoint Y.over) 2
  haveI : AddGroup.FG
      (AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Y.over)) 2) := by
    have h2 : @Module.Finite ℤ
        (AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Y.over)) 2)
        _ _ (@AddCommGroup.toIntModule _ _) := by
      convert hfin using 1
      exact Subsingleton.allEq _ _
    exact Module.Finite.iff_addGroup_fg.mp h2
  have htors : Finite ↥(AddCommGroup.torsion
      (AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Y.over)) 2)) :=
    TauCeti.AddCommGroup.finite_torsion_of_fg _
  have htorsSet : {x : AlgebraicTopology.Singular.Homology ℤ
        (TopCat.of (ComplexPoint Y.over)) 2 |
      ∃ n : ℕ, n ≠ 0 ∧ n • x = 0}.Finite := by
    have hset : {x : AlgebraicTopology.Singular.Homology ℤ
          (TopCat.of (ComplexPoint Y.over)) 2 |
        ∃ n : ℕ, n ≠ 0 ∧ n • x = 0} =
        ↑(AddCommGroup.torsion
          (AlgebraicTopology.Singular.Homology ℤ
            (TopCat.of (ComplexPoint Y.over)) 2)) := by
      ext x
      rw [Set.mem_ofPred_eq, SetLike.mem_coe, AddCommGroup.mem_torsion]
      constructor
      · rintro ⟨n, hn, hnx⟩
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hnx⟩
      · intro hx
        obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
        exact ⟨n, hn.ne', hnx⟩
    rw [hset]
    exact Set.finite_coe_iff.mpr htors
  by_cases hne : {β : ↥(projectiveEffectiveCurveHomology Y.over) |
      integralToNumericalCurveClass Y.over β = ν.1}.Nonempty
  · obtain ⟨β₀, hβ₀⟩ := hne
    let f : ↥(projectiveEffectiveCurveHomology Y.over) →
        AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Y.over)) 2 :=
      fun β => IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2
        (β.1 - β₀.1)
    have hinj : Set.InjOn f {β : ↥(projectiveEffectiveCurveHomology Y.over) |
        integralToNumericalCurveClass Y.over β = ν.1} := by
      intro β₁ _ β₂ _ hEq
      apply Subtype.ext
      have hsub : β₁.1 - β₀.1 = β₂.1 - β₀.1 :=
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2).injective
          hEq
      calc β₁.1 = (β₁.1 - β₀.1) + β₀.1 := (sub_add_cancel β₁.1 β₀.1).symm
        _ = (β₂.1 - β₀.1) + β₀.1 := by rw [hsub]
        _ = β₂.1 := sub_add_cancel β₂.1 β₀.1
    have hsub : f '' {β : ↥(projectiveEffectiveCurveHomology Y.over) |
        integralToNumericalCurveClass Y.over β = ν.1} ⊆
        {x : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Y.over)) 2 |
          ∃ n : ℕ, n ≠ 0 ∧ n • x = 0} := by
      rintro _ ⟨β, hβ, rfl⟩
      obtain ⟨n, hn, hnt⟩ := integralToNumericalCurveClass_difference_torsion Y β β₀
        (by rw [hβ, hβ₀])
      refine ⟨n, hn, ?_⟩
      show n • IntegralKronecker.homologyComparison
          (TopCat.of (ComplexPoint Y.over)) 2 (β.1 - β₀.1) = 0
      rw [← map_nsmul, hnt, map_zero]
    exact (htorsSet.subset hsub).of_finite_image hinj
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

end HodgeAtoms
