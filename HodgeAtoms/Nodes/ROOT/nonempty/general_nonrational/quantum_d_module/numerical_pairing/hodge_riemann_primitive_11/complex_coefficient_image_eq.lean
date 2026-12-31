module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class

import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.real_class_agrees
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.coefficient_compatibility

public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- The complex coefficient image of the first Chern class of the ample bundle equals the
complexification of the real polarization class. -/
@[blueprint "HodgeAtoms.hodgeRiemannPrimitive11_complexCoefficientImage_eq"]
theorem hodgeRiemannPrimitive11_complexCoefficientImage_eq
    (N : ℕ) (hN : 2 ≤ N)
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension N Y.structureMap]
    (hProjective : IsGrothendieckProjective Y.structureMap)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : HodgeAtoms.IsAmple Y.scheme A) :
    let X := AlgebraicGeometry.ComplexPoint Y.over
    let T := TopCat.of X
    let H2R := T.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2
    let H2C := T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let EU : ∀ (k : Type) [CommRing k],
        T.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
          (ModuleCat.of k (ULift.{0} k)) 2 ≅ T.singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) 2 :=
      fun k _ => (HomologicalComplex.homologyFunctor _ _ 2).mapIso
        (HodgeAtoms.singularCochainULiftIso k T).1
    let c : H2R → H2C := fun v =>
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 2
        ((EU ℝ).inv v))
    let omega := (HodgeAtoms.cochainModelComparison ℝ T 2).hom
      (HodgeAtoms.realPolarizationClass Y N hProjective A hA)
    letI : T2Space X :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class N Y.over).1.2.2.1
    letI : SecondCountableTopology X :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class N Y.over).1.2.2.2.1
    HodgeAtoms.complexCoefficientImage Y.over N A = c omega := by
  intro X T H2R H2C EU c omega
  let : T2Space X :=
    (analytic_manifold_orientation_fundamental_class N Y.over).1.2.2.1
  let : SecondCountableTopology X :=
    (analytic_manifold_orientation_fundamental_class N Y.over).1.2.2.2.1
  let x := algebraicLineBundleFirstChernClass Y.over N A
  have hω : omega = (EU ℝ).hom
      ((singularCoefficientChange (Int.castRingHom ℝ) T).1.2 2
        ((EU ℤ).inv ((cochainModelComparison ℤ T 2).hom x))) := by
    dsimp only [omega]
    rw [realPolarizationClass_eq_change_of_algebraicLineBundleFirstChernClass]
    have h := primitiveFormRealClassAgrees T 2 x
    rw [singularCohomologyULiftEquiv.eq_def, singularCohomologyULiftEquiv.eq_def] at h
    exact h
  rw [hω]
  refine Eq.trans ?_ (primitiveFormCoefficientCompatibility T 2 x)
  refine Eq.trans ?_ (rationalToComplexCohomology_apply T 2 _).symm
  rw [complexCoefficientImage.eq_def, (rationalToComplexBettiCoefficients T).2.2.1 2]
  exact Eq.refl _

end HodgeAtoms
