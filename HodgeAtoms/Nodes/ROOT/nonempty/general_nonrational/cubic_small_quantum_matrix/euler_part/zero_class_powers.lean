module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.power_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_class_powers.complex_top_integral
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
public import Hironaka.Manifold.DisjointUnion.Defs
import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.Sigma.Interval
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.List
import Mathlib.Topology.Order.Separable
import Mathlib.Topology.Order.WithTop
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- On a smooth cubic fourfold, the degree-zero three-point correlator of `P`, `P^j`, `P^k` is `3` when `j + k = 3` and `0` otherwise. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_class_powers"]
theorem cubicEuler_zero_class_powers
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
      let input : Fin 5 → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint V.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) := fun j =>
        DirectSum.congrLinearEquiv (fun r =>
          (actualComplexPointSingularCohomologyULiftIso V.over ℂ r).toLinearEquiv) (φ j).val
      ∀ j k : Fin 5, numericalPrimaryCorrelator V 3 0 ![input 1, input j, input k] =
        if j.val + k.val = 3 then 3 else 0 := by
  intro Yoh V X i P power powerU OX φ _hφP input
  intro j k
  -- Reinstall the geometric instances that were let-bound in the statement.
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.structureMap :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  haveI : IsProjective V.over.hom := V.projective
  haveI : IsProjective V.structureMap := V.projective
  haveI : AlgebraicGeometry.Smooth V.structureMap := V.smooth
  haveI : AlgebraicGeometry.Smooth V.over.hom := V.smooth
  haveI : AlgebraicGeometry.IsIntegral V.scheme := V.isIntegral
  haveI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
  haveI : ConnectedSpace V.scheme := inferInstance
  haveI : ConnectedSpace ↥V.over.left := inferInstance
  haveI : IsProper V.over.hom := IsProjective.isProper (f := V.structureMap)
  haveI : IsProper V.structureMap := IsProjective.isProper (f := V.structureMap)
  -- Degree-zero correlator is the integral of the triple cup product.
  have hCorr : numericalPrimaryCorrelator V 3 0 ![input 1, input j, input k] =
      integration 4 V.over
        (DirectSum.lmap (fun r =>
          (cochainModelComparison ℂ (TopCat.of (ComplexPoint V.over)) r).symm.toLinearEquiv.toLinearMap)
          (input 1 * input j * input k)) := by
    have h := (degree_zero_primary_correlators V 4).1 (input 1) (input j) (input k)
    exact h
  rw [hCorr]
  -- Homogeneity of inputs.
  have hHom : ∀ (m : Fin 5), ∃ (a : ↥((TopCat.of (ComplexPoint V.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * m.val))),
      input m = DirectSum.of _ (2 * m.val) a := by
    intro m
    refine ⟨(actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * m.val)).toLinearEquiv
      ((complexCoefficients V.analyticPoint (2 * m.val)).1.1 (powerU m.val)), ?_⟩
    change DirectSum.congrLinearEquiv _ (φ m).val = _
    rw [_hφP m]
    exact congrLinearEquiv_of _ _ _
  obtain ⟨a1, ha1⟩ := hHom 1
  obtain ⟨aj, haj⟩ := hHom j
  obtain ⟨ak, hak⟩ := hHom k
  have hprod : input 1 * input j * input k =
      DirectSum.of _ (2 + 2 * j.val + 2 * k.val)
        ((TopCat.of (ComplexPoint V.over)).singularCup ℂ (CategoryTheory.MonoidalCategory.leftUnitor _).inv
          (CategoryTheory.MonoidalCategory.leftUnitor _).hom _ _ _ rfl
          ((TopCat.of (ComplexPoint V.over)).singularCup ℂ (CategoryTheory.MonoidalCategory.leftUnitor _).inv
            (CategoryTheory.MonoidalCategory.leftUnitor _).hom _ _ _ rfl a1 aj) ak) := by
    rw [ha1, haj, hak]
    have hmul := (singularCohomologyCupAlgebra (TopCat.of (ComplexPoint V.over)) ℂ).1
    rw [hmul, hmul]
    rfl
  rw [hprod]
  have hlmap : DirectSum.lmap
      (fun r => (cochainModelComparison ℂ (TopCat.of (ComplexPoint V.over)) r).symm.toLinearEquiv.toLinearMap)
      (DirectSum.of _ (2 + 2 * j.val + 2 * k.val)
        ((TopCat.of (ComplexPoint V.over)).singularCup ℂ (CategoryTheory.MonoidalCategory.leftUnitor _).inv
          (CategoryTheory.MonoidalCategory.leftUnitor _).hom _ _ _ rfl
          ((TopCat.of (ComplexPoint V.over)).singularCup ℂ (CategoryTheory.MonoidalCategory.leftUnitor _).inv
            (CategoryTheory.MonoidalCategory.leftUnitor _).hom _ _ _ rfl a1 aj) ak)) =
      (DirectSum.of _ (2 + 2 * j.val + 2 * k.val)
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint V.over)) (2 + 2 * j.val + 2 * k.val)).symm.toLinearEquiv
          (((TopCat.of (ComplexPoint V.over)).singularCup ℂ (CategoryTheory.MonoidalCategory.leftUnitor _).inv
            (CategoryTheory.MonoidalCategory.leftUnitor _).hom _ _ _ rfl
            ((TopCat.of (ComplexPoint V.over)).singularCup ℂ (CategoryTheory.MonoidalCategory.leftUnitor _).inv
              (CategoryTheory.MonoidalCategory.leftUnitor _).hom _ _ _ rfl a1 aj) ak)))) := by
    simp
  rw [hlmap]
  by_cases hsum : j.val + k.val = 3
  · rw [if_pos hsum]
    let Pc : (TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint V.over))).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint V.over))).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint V.over))).1).hom).hom P
    have hPc1 : a1 = (singularCohomologyCupPower (TopCat.of (ComplexPoint V.over)) Pc).1 1 := by
      have h := complexCoefficients_cupPower V.over P 1
      have hIn : input 1 = DirectSum.of (fun i =>
          ↥((TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) i)) (2 * (1 : Fin 5).val)
          ((actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * (1 : Fin 5).val)).toLinearEquiv
            ((complexCoefficients V.analyticPoint (2 * (1 : Fin 5).val)).1.1
              (powerU (1 : Fin 5).val))) := by
        change DirectSum.congrLinearEquiv _ (φ 1).val = _
        rw [_hφP 1]
        exact congrLinearEquiv_of _ _ _
      have hA1 : a1 = (actualComplexPointSingularCohomologyULiftIso V.over ℂ
          (2 * (1 : Fin 5).val)).toLinearEquiv
          ((complexCoefficients V.analyticPoint (2 * (1 : Fin 5).val)).1.1
            (powerU (1 : Fin 5).val)) :=
        DirectSum.of_injective (2 * (1 : Fin 5).val) (ha1.symm.trans hIn)
      rw [hA1]
      exact h
    have hPcJ : aj = (singularCohomologyCupPower (TopCat.of (ComplexPoint V.over)) Pc).1 j.val := by
      have h := complexCoefficients_cupPower V.over P j.val
      have hIn : input j = DirectSum.of (fun i =>
          ↥((TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) i)) (2 * j.val)
          ((actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * j.val)).toLinearEquiv
            ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val))) := by
        change DirectSum.congrLinearEquiv _ (φ j).val = _
        rw [_hφP j]
        exact congrLinearEquiv_of _ _ _
      have hA1 : aj = (actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * j.val)).toLinearEquiv
          ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val)) :=
        DirectSum.of_injective (2 * j.val) (haj.symm.trans hIn)
      rw [hA1]
      exact h
    have hPcK : ak = (singularCohomologyCupPower (TopCat.of (ComplexPoint V.over)) Pc).1 k.val := by
      have h := complexCoefficients_cupPower V.over P k.val
      have hIn : input k = DirectSum.of (fun i =>
          ↥((TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) i)) (2 * k.val)
          ((actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * k.val)).toLinearEquiv
            ((complexCoefficients V.analyticPoint (2 * k.val)).1.1 (powerU k.val))) := by
        change DirectSum.congrLinearEquiv _ (φ k).val = _
        rw [_hφP k]
        exact congrLinearEquiv_of _ _ _
      have hA1 : ak = (actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * k.val)).toLinearEquiv
          ((complexCoefficients V.analyticPoint (2 * k.val)).1.1 (powerU k.val)) :=
        DirectSum.of_injective (2 * k.val) (hak.symm.trans hIn)
      rw [hA1]
      exact h
    have hChild := cubicEuler_zero_class_powers_complexTopIntegral F hF hhom hsmooth j k hsum
    rw [hPc1, hPcJ, hPcK]
    exact hChild
  · rw [if_neg hsum]
    have hdeg : 2 + 2 * j.val + 2 * k.val ≠ 8 := by omega
    -- A homogeneous element outside the top degree integrates to 0.
    have hInt : ∀ (n : ℕ) (z : AlgebraicTopology.Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) n),
        n ≠ 8 → integration 4 V.over (DirectSum.of _ n z) = 0 := by
      intro n z hn
      change integration 4 V.over (DirectSum.of _ n z) = 0
      -- integration is the degree-8 component followed by the trace.
      have hcomp : DirectSum.component ℂ ℕ (fun k => AlgebraicTopology.Singular.Cohomology ℂ
          (TopCat.of (ComplexPoint V.over)) k) 8 (DirectSum.of _ n z) = 0 := by
        have h1 : DirectSum.component ℂ ℕ (fun k => AlgebraicTopology.Singular.Cohomology ℂ
            (TopCat.of (ComplexPoint V.over)) k) 8 (DirectSum.of _ n z) =
            DirectSum.component ℂ ℕ (fun k => AlgebraicTopology.Singular.Cohomology ℂ
              (TopCat.of (ComplexPoint V.over)) k) 8 (DirectSum.lof ℂ ℕ _ n z) := by
          rw [DirectSum.lof_eq_of]
        rw [h1, DirectSum.component.of, dif_neg hn]
      -- Unfold integration to its trace∘component form.
      unfold integration
      simp [hcomp]
    exact hInt _ _ hdeg

end HodgeAtoms
