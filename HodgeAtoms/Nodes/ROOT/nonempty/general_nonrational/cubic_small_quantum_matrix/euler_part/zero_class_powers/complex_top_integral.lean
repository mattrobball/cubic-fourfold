module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_class_powers.complex_top_integral.rational_hyperplane_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_class_powers.complex_top_integral.coefficient_power_integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_class_powers.complex_top_integral.triple_cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For a smooth cubic fourfold, the complex integral of the triple cup of the
complexified hyperplane powers is 3 when the total degree is 8. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_class_powers.complex_top_integral"]
theorem cubicEuler_zero_class_powers_complexTopIntegral
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth :
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (j k : Fin 5) (hsum : j.val + k.val = 3) :
    let Yoh := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Yoh.left
        isIntegral := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
        structureMap := Yoh.hom
        smooth := hsmooth
        projective := cubicHypersurface_isProjective F hF hhom hsmooth }
    letI : AlgebraicGeometry.Smooth Yoh.hom := hsmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Yoh.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Yoh.hom :=
      cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Yoh.left :=
      (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : QuasiSeparated Yoh.hom := inferInstance
    letI : QuasiSeparatedSpace Yoh.left := quasiSeparatedSpace_of_quasiSeparated Yoh.hom
    letI : ConnectedSpace Yoh.left := inferInstance
    letI : IsProjective V.over.hom := V.projective
    letI : AlgebraicGeometry.Smooth V.over.hom := V.smooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
    letI : ConnectedSpace ↥V.over.left := inferInstance
    letI : IsProper V.over.hom := IsProjective.isProper (f := V.structureMap)
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    let i : X ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : AlgebraicGeometry.Smooth X.hom := hsmooth
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass X i
    let Pc : (TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint V.over))).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint V.over))).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint V.over))).1).hom).hom P
    let p1 := (singularCohomologyCupPower (TopCat.of (ComplexPoint V.over)) Pc).1 1
    let pj := (singularCohomologyCupPower (TopCat.of (ComplexPoint V.over)) Pc).1 j.val
    let pk := (singularCohomologyCupPower (TopCat.of (ComplexPoint V.over)) Pc).1 k.val
    let c1 := (TopCat.of (ComplexPoint V.over)).singularCup ℂ (CategoryTheory.MonoidalCategory.leftUnitor _).inv
      (CategoryTheory.MonoidalCategory.leftUnitor _).hom (2 * 1) (2 * j.val) (2 * 1 + 2 * j.val) rfl p1 pj
    let c := (TopCat.of (ComplexPoint V.over)).singularCup ℂ (CategoryTheory.MonoidalCategory.leftUnitor _).inv
      (CategoryTheory.MonoidalCategory.leftUnitor _).hom (2 * 1 + 2 * j.val) (2 * k.val) (2 + 2 * j.val + 2 * k.val) rfl c1 pk
    integration 4 V.over (DirectSum.of _ (2 + 2 * j.val + 2 * k.val) ((cochainModelComparison ℂ (TopCat.of (ComplexPoint V.over)) (2 + 2 * j.val + 2 * k.val)).symm.toLinearEquiv c)) = 3 := by
  intro Yoh V X i P Pc p1 pj pk c1 c
  haveI : AlgebraicGeometry.Smooth V.over.hom := V.smooth
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  haveI : IsProjective V.over.hom := V.projective
  haveI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
  haveI : ConnectedSpace V.over.left := inferInstance
  have hrat := cubicHyperplanePowerFourRationalIntegral F hF hhom hsmooth
  have hcoeff := complexIntegration_coefficientChange_cupPower 4 V.over P
  have htriple := cubicComplexCupPowerTriple 4 V.over Pc j.val k.val
  have hdeg : 1 + j.val + k.val = 4 := by omega
  rw [hdeg] at htriple
  rw [htriple, hcoeff, hrat]
  norm_num

end HodgeAtoms
