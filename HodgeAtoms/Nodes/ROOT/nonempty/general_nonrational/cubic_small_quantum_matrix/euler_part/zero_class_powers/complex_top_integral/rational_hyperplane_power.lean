module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.fourth_cup_power
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate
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

/-- The rational integral of the fourth cup power of the hyperplane class of a smooth cubic
fourfold is three. -/
@[blueprint "complex_top_integral.rational_hyperplane_power"]
theorem cubicHyperplanePowerFourRationalIntegral
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth :
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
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
    let T := TopCat.of (ComplexPoint V.over)
    let qPower := (singularCohomologyCupPower T P).1
    rationalIntegration 4 V.over
      (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 8
        ((cochainModelComparison ℚ T 8).symm.toLinearEquiv (qPower 4))) = 3 := by
  intro Yoh V X i P T qPower
  let : Smooth Yoh.hom := hsmooth
  let : SmoothOfRelativeDimension 4 Yoh.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  let : IsProjective Yoh.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  let ι : Yoh ⟶ (standardProjectiveO1 5).1 := i
  let : IsClosedImmersion ι.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  let : SecondCountableTopology (ComplexPoint Yoh) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint Yoh)
  let bundleData := hyperplaneCycleClass F hF hhom hsmooth
  let L := Classical.choose bundleData
  obtain ⟨hL, hbase, hcoord, -⟩ := Classical.choose_spec bundleData
  let := hL
  have hchern := serreCore_integralFirstChernClass F hF hhom hsmooth ι rfl L hL hbase
    (fun j k z hj hk => by
      beta_reduce
      rw [complexChartCoordinate_eq_mk]
      exact hcoord j k z hj hk)
  have hP : P = (integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom
      (integralFirstChernClass 4 (ComplexPoint Yoh) L.Fiber)) := by
    rw [hchern]
    have hsep : Yoh.left.IsSeparated := by
      rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Yoh.hom]
      infer_instance
    exact (hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass Yoh ι).trans
      (rationalFirstChern_eq_of_constantDimension Yoh 4 hsep _)
  rw [show qPower 4 = _ from singularCohomologyCupPower_four T P, hP]
  exact hyperplane_powers_intersection_number F hF hhom hsmooth

end HodgeAtoms
