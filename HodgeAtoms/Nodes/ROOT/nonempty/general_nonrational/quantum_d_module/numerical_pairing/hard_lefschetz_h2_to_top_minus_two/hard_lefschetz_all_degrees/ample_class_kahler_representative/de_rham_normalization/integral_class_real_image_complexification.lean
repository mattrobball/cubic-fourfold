module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.integral_class_rational_to_complex_eq_complexification
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.singular_cohomology_complexification
public import SymplecticGeometry.AlgebraicTopology.Cohomology.RealImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.integral_cocycle_cast_simplex_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.real_cocycle_represents_real_image
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period

public section

open CategoryTheory
open scoped Simplicial TensorProduct

namespace HodgeAtoms

/-- For an integral singular cohomology class, the rational-to-complex image equals the
complexification of `1` tensor its real image. -/
@[blueprint "integral_class_real_image_complexification"]
theorem integralClassRationalToComplexEqComplexification (X : TopCat.{0}) (n : ℕ)
    (e : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    rationalToComplexCohomology X n
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ X).1).hom
          (((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 n).hom e)) =
      singularCohomologyComplexification X n
        (1 ⊗ₜ[ℝ] X.singularCohomologyRealImageAddMonoidHom n e) := by
  rw [integralClassRationalToComplexTower]
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ))) n e
  have hz' : (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ))).sc n).homologyπ).hom z = e := hz
  rw [← hz']
  obtain ⟨wR, -, hR⟩ := integralCocycleCastSimplexValues X n ℝ z
  obtain ⟨wC, hC1, hC2⟩ := integralCocycleCastSimplexValues X n ℂ z
  rw [← hC1, complexCocycleRepresentsComplexification X n wC wR (fun σ => by
    rw [hC2, hR]; simp), realCocycleRepresentsRealImage X n z wR hR]

end HodgeAtoms
