module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.hyperplane_kronecker_chern
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On a smooth cubic fourfold the tangent first Chern class pairs to three with every degree-one class. -/
@[blueprint "degree_one_tangent_pairing"]
theorem degreeOneTangentPairing
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let Y := («def.cubic_fourfold» F hF hhom hSmooth).2.1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left
        isIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral Y.left)
        structureMap := Y.hom
        smooth := inferInstanceAs (AlgebraicGeometry.Smooth Y.hom)
        projective := inferInstanceAs (IsProjective Y.hom) }
    letI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
    letI : IsProjective V.over.hom := V.projective
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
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
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let HQ : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let P : HC 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ Ttop).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Ttop).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ Ttop).1).hom).hom
        (hyperplaneClass Y i : HQ 2)
    let degOne (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        Prop :=
      (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) = 1
    ∀ β, degOne β → (HodgeAtoms.tangentFirstChernClass V.over 4).2.2 β = 3 := by
  intros
  rename_i Y V i Ttop HQ HC P degOne β hβ
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : IsProjective Y.hom :=
    cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
  letI : IsProjective V.over.hom := V.projective
  letI : AlgebraicGeometry.Smooth V.over.hom := V.smooth
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint V.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology V.over
  let hYV : Y = V.over := by rfl
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  simp only [HodgeAtoms.tangentFirstChernClass, AddMonoidHom.comp_apply]
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.over.left :=
    ⟨(ihom (canonicalSheaf V.over 4)).obj
        (SheafOfModules.unit V.over.left.ringCatSheaf),
      (determinant_tangent_iso_dual_canonical V.over 4).2⟩
  let TV : TopCat := TopCat.of (AlgebraicGeometry.ComplexPoint V.over)
  change
    (TV.singularKronecker ℤ 2
      ((HodgeAtoms.cochainModelComparison ℤ TV 2).hom
        (HodgeAtoms.algebraicLineBundleFirstChernClass V.over 4 L))).hom
      (HodgeAtoms.IntegralKronecker.homologyComparison TV 2 β) = 3
  rw [← HodgeAtoms.IntegralKronecker.pairing_eq_singularKronecker]
  let OX1 : TauCeti.AlgebraicGeometry.InvertibleSheaf V.over.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
      (standardProjectiveO1 5).2
  letI : AlgebraicGeometry.IsClosedImmersion i.left :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hHyper :=
    HodgeAtoms.hyperplaneClass_kronecker_eq_chern_pairing V.over 4 i β
  have hO1 :
      (TV.integralKronecker 2
        ((TV.integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ TV 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass V.over 4 OX1))))
        (HodgeAtoms.IntegralKronecker.homologyComparison TV 2 β) = 1 := by
    have hCast :
        (((TV.integralKronecker 2
          ((TV.integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ TV 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass V.over 4 OX1))))
          (HodgeAtoms.IntegralKronecker.homologyComparison TV 2 β) : ℤ) : ℂ) = 1 := by
      simpa [TV, Ttop, P, degOne, hYV] using hHyper.symm.trans hβ
    exact_mod_cast hCast
  have hClass :
      HodgeAtoms.algebraicLineBundleFirstChernClass V.over 4 L =
        3 • HodgeAtoms.algebraicLineBundleFirstChernClass V.over 4 OX1 := by
    have hSheaf :=
      «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf»
        F hF hhom hSmooth
    obtain ⟨⟨eDual⟩, ⟨eCubeSheaf⟩⟩ := hSheaf
    let cube : TauCeti.AlgebraicGeometry.InvertibleSheaf V.over.left :=
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct OX1 OX1) OX1
    have hcubeObj : cube.obj =
        TauCeti.SheafOfModules.tensorProduct V.over.left.sheaf
          (TauCeti.SheafOfModules.tensorProduct V.over.left.sheaf OX1.obj OX1.obj) OX1.obj := by
      simp only [cube, TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj]
      rfl
    have eLcube : L.obj ≅ cube.obj :=
      eDual ≪≫ eCubeSheaf ≪≫ eqToIso hcubeObj.symm
    calc
      _ = HodgeAtoms.algebraicLineBundleFirstChernClass V.over 4 cube :=
        HodgeAtoms.algebraicLineBundleFirstChernClass_of_iso V.over 4 ⟨eLcube⟩
      _ = 3 • HodgeAtoms.algebraicLineBundleFirstChernClass V.over 4 OX1 := by
        dsimp [cube]
        rw [HodgeAtoms.algebraicLineBundleFirstChernClass_tensor,
          HodgeAtoms.algebraicLineBundleFirstChernClass_tensor]
        norm_num [three_nsmul, add_assoc]
  have hPairClass := congrArg (fun c =>
    (TV.integralKronecker 2
      ((TV.integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ TV 2).hom c)))
      (HodgeAtoms.IntegralKronecker.homologyComparison TV 2 β)) hClass
  calc
    (TV.integralKronecker 2
        ((TV.integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ TV 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass V.over 4 L))))
        (HodgeAtoms.IntegralKronecker.homologyComparison TV 2 β) =
      (TV.integralKronecker 2
        ((TV.integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ TV 2).hom
            (3 • HodgeAtoms.algebraicLineBundleFirstChernClass V.over 4 OX1))))
        (HodgeAtoms.IntegralKronecker.homologyComparison TV 2 β) := hPairClass
    _ = 3 * (TV.integralKronecker 2
        ((TV.integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ TV 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass V.over 4 OX1))))
        (HodgeAtoms.IntegralKronecker.homologyComparison TV 2 β) := by simp
    _ = 3 := by rw [hO1]; norm_num

end HodgeAtoms
