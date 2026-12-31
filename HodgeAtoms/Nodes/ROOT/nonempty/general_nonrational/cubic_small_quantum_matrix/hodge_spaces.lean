module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.hodge_spaces_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.hodge_spaces_primitive
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical ContDiff Manifold

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a smooth cubic fourfold `X` over `ℂ` whose rational `(2,2)` classes are the multiples of
`P^2`, the space `A_X` has dimension five with basis the images of `1, P, P^2, P^3, P^4`, and
`V_X` is the one-dimensional space `H^{3,1}(X)` placed in degree four. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.hodge_spaces"]
theorem cubicSmallQuantumHodgeSpaces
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
    letI : IsProper (Yoh.left ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Yoh.hom)
    letI hSmoothOver : Smooth (Yoh.left ↘ Spec (.of ℂ)) := hsmooth
    letI : IsProjective V.over.hom := V.projective
    letI : Smooth V.over.hom := V.smooth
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
    letI : Smooth X.hom := hsmooth
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass X i
    let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
    let powerU : ∀ a : ℕ,
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * a)).obj (Opposite.op (TopCat.of V.analyticPoint)) :=
      fun a => (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * a)).inv.hom (power a)
    let OX : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme :=
      ⟨HodgeAtoms.restrictedSerreBundle F hF hhom hsmooth,
        by
          dsimp [HodgeAtoms.restrictedSerreBundle]
          let hAmbient : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
              (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) :=
            HodgeAtoms.restrictedSerreBundle_ambientTwist_isInvertible
          exact @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
            _ _ (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) hAmbient⟩
    HodgeStructure.Pure.hodgeClasses 2 (pureHodgeStructureDegree V 2) =
        Submodule.span ℚ {powerU 2} →
      (Module.finrank ℂ (hodgeClassSpaces V).1.1 = 5) ∧
      (Module.finrank ℂ (hodgeClassSpaces V).1.2 = 1) ∧
      (letI : IsManifold 𝓘(ℝ, Fin (TopologicalSpace.dim V.scheme) → ℂ) ∞ V.analyticPoint :=
        IsManifold.restrictScalars ℝ
          (inferInstance :
            IsManifold 𝓘(ℂ, Fin (TopologicalSpace.dim V.scheme) → ℂ) ∞ V.analyticPoint)
       (hodgeClassSpaces V).1.2 =
        (hodgeComponentULift (E := Fin (TopologicalSpace.dim V.scheme) → ℂ)
          V.analyticPoint 3 1).map (DirectSum.lof ℂ ℕ _ (3 + 1))) ∧
      (∃ (b : Module.Basis (Fin 5) ℂ (hodgeClassSpaces V).1.1),
        ∀ j : Fin 5, (b j).val = DirectSum.of _ (2 * j.val)
          ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val))) := by
  intro Yoh V X i P power powerU OX hHdg
  have hA := cubicSmallQuantumHodgeSpacesAmbient F hF hhom hsmooth hHdg
  have hV := cubicSmallQuantumHodgeSpacesPrimitive F hF hhom hsmooth
  exact ⟨hA.1, hV.1, hV.2, hA.2⟩

end HodgeAtoms
