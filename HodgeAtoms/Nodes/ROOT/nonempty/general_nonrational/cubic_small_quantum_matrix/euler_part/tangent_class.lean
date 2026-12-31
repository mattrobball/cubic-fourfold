module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_class.power_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_class.rational_core
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
import Hironaka.Manifold.DisjointUnion.Defs
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Graded
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Graded.External
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.UniformSpace.Closeds
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- On a smooth cubic fourfold, the complexified first Chern class of the tangent bundle is three times the hyperplane member of the hyperplane-power basis. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_class"]
theorem cubicEuler_tangent_class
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
    ∀ (φ : Module.Basis (Fin 5) ℂ (hodgeClassSpaces V).1.1)
      (_hφP : ∀ j : Fin 5, (φ j).val = DirectSum.of _ (2 * j.val)
        ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val))),
      DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) r) 2
          (complexifiedTangentChernClass V) =
        (3 : ℂ) • complexPointULiftToBetti V.over (φ 1).val := by
  intro Yoh V X i P power powerU OX φ hφ
  haveI : IsProjective V.over.hom := V.projective
  haveI : Smooth V.over.hom := V.smooth
  haveI : IsProper V.over.hom := IsProjective.isProper (f := V.over.hom)
  haveI : Smooth X.hom := hsmooth
  haveI : IsProjective X.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  have h1 : (φ 1).val = DirectSum.of _ (2 : ℕ)
      ((complexCoefficients V.analyticPoint 2).1.1 (powerU 1)) := by
    simpa using hφ 1
  have hsmul : ∀ (x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) 2),
      (3 : ℂ) • DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) r) 2 x =
        DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) r) 2 ((3 : ℂ) • x) := by
    intro x
    rw [DirectSum.of_smul]
  have toX_of : ∀ (r : ℕ)
      (a : ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj
          (Opposite.op (TopCat.of (ComplexPoint V.over))))),
      complexPointULiftToBetti V.over
          (DirectSum.of (fun r => ↥((TauCeti.singularCohomologyFunctor
            (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj
              (Opposite.op (TopCat.of (ComplexPoint V.over))))) r a) =
        DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) r) r
          (((actualComplexPointSingularCohomologyULiftIso V.over ℂ r).toLinearEquiv.trans
            (complexBettiCompare (TopCat.of (ComplexPoint V.over)) r)) a) := by
    intro r a
    exact DFinsupp.mapRange_single (hf := fun r =>
      ((actualComplexPointSingularCohomologyULiftIso V.over ℂ r).toLinearEquiv.trans
        (complexBettiCompare (TopCat.of (ComplexPoint V.over)) r)).map_zero)
  have hRHS : complexPointULiftToBetti V.over (φ 1).val =
      DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) r) 2
        (((actualComplexPointSingularCohomologyULiftIso V.over ℂ 2).toLinearEquiv.trans
          (complexBettiCompare (TopCat.of (ComplexPoint V.over)) 2))
            ((complexCoefficients V.analyticPoint 2).1.1 (powerU 1))) := by
    rw [h1]
    exact toX_of 2 _
  rw [hRHS, hsmul]
  have hcore2 :
      complexifiedTangentChernClass V =
        (3 : ℂ) • (((actualComplexPointSingularCohomologyULiftIso V.over ℂ 2).toLinearEquiv.trans
          (complexBettiCompare (TopCat.of (ComplexPoint V.over)) 2))
            ((complexCoefficients V.analyticPoint 2).1.1 (powerU 1))) := by
    have hs1 : (standardProjectiveO1 5).2.obj =
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1 := rfl
    have hs2 : i.left = cubicHypersurfaceInclusion F hF hhom := rfl
    have hpow1 : power 1 = P := tangentClass_power_one (TopCat.of (ComplexPoint X)) (K := ℚ) P
    unfold complexifiedTangentChernClass
    dsimp only
    rw [complexBettiCompare_eq_choose]
    rw [← map_smul]
    congr 1
    have h3nat : ((3 : ℂ) • ((complexCoefficients V.analyticPoint 2).1.1 (powerU 1))) =
        ((3 : ℕ) • ((complexCoefficients V.analyticPoint 2).1.1 (powerU 1))) :=
      Nat.cast_smul_eq_nsmul ℂ 3 _
    rw [h3nat]
    refine Eq.trans (congrArg _ ?_) (map_nsmul _ _ _)
    have hPU : powerU 1 = (actualComplexPointSingularCohomologyULiftIso V.over ℚ 2).toLinearEquiv.symm (power 1) := rfl
    rw [hPU]
    refine Eq.trans (congrArg _ ?_) (map_nsmul _ _ _)
    rw [hpow1]
    exact cubicEuler_tangent_rational_core F hF hhom hsmooth
  rw [hcore2]

end HodgeAtoms
