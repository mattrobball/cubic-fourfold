module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.poincare_powers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.primitive_degree_four
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_class_powers
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part_public.cubicEulerConclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part_public.cubicEulerConclusion.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
public import Hironaka.Manifold.DisjointUnion.Defs
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Sigma.Interval
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes


universe u

/-- Every effective numerical curve class is the class of a 1-cycle. -/
theorem effectiveClass_exists_rep {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f]
    (β : ↥(effectiveNumericalCurveClasses f)) :
    ∃ (w : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup Y)
      (hw : QuotientAddGroup.mk w ∈ effectiveNumericalCurveClasses f),
      β = ⟨QuotientAddGroup.mk w, hw⟩ := by
  obtain ⟨b, hb⟩ := β
  induction b using QuotientAddGroup.induction_on with
  | H w => exact ⟨w, hb, rfl⟩


attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Specialisation of the restricted quantum Euler operator to the smooth cubic fourfold
`V` of `F`, with inclusion `i` in `P⁵`, `P` the hyperplane class, and `φ` the
hyperplane-power basis `(1, P, P², P³, P⁴)` of its five-dimensional ambient Hodge space
(`_hφP`, `deg j = 2 * j`). Let `z` be an effective 1-cycle of degree one against
`O_V(1) = i^* O(1)` (`_hline`). Put `a = (1/3) ⟨P, P², P⁴⟩_{0,3,ℓ}` and
`b = (1/3) ⟨P, P³, P³⟩_{0,3,ℓ}`. At zero bulk `x = (u, t₂, t₃, t₄) = 0` there is
the Novikov variable `q` supported at the line class `ℓ` of `z`, so that the
zero-bulk image of `κ` in this basis is `3 M`, whose columns are the classes `P`, `P²`,
`a q · 1 + P³`, `b q · P + P⁴`, `a q · P²` written explicitly, and it vanishes on the
primitive part. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part"]
theorem cubicSmallQuantumEulerPart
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
    ∀ (A : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme) (hA : IsAmple V.scheme A)
      (φ : Module.Basis (Fin 5) ℂ (hodgeClassSpaces V).1.1) (deg : Fin 5 → ℕ)
      (hφ : ∀ j, ∃ (p : ℕ)
        (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree V p)),
        deg j = 2 * p ∧
          (φ j).val = DirectSum.of _ (2 * p)
            ((complexCoefficients V.analyticPoint (2 * p)).1.1 a))
      (_hφP : ∀ j : Fin 5, (φ j).val = DirectSum.of _ (2 * j.val)
        ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val)))
      (hunit : (φ 0).val = DirectSum.of _ 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of V.analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of V.analyticPoint))))
      (hdeg2 : ∀ i : Fin 5, 1 ≤ i.val → i.val ≤ 1 → deg i = 2)
      (hdeg : ∀ i : Fin 5, 1 < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
      (_hdegpow : ∀ j : Fin 5, deg j = 2 * j.val)
      (hms : (1:ℕ) ≤ 4)
      (L : ℕ)
      (ee : Module.Basis (Fin (L + 1)) ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) n))
      (z : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V.scheme)
      (hz : QuotientAddGroup.mk z ∈ effectiveNumericalCurveClasses V.structureMap)
      (_hline : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap OX z = 1),
      cubicEulerConclusion V A hA φ deg hφ hunit hdeg2 hdeg hms L ee z hz := by
  intro Yoh V X i P power powerU OX A hA φ deg hφ hφP hunit hdeg2 hdeg hdegpow hms L ee z hz hline
  obtain ⟨-, -, e, he, -⟩ := curve_classes F hF hhom hsmooth
  have hDℓ : e ⟨QuotientAddGroup.mk z, hz⟩ = 1 := by
    have h : ((e ⟨QuotientAddGroup.mk z, hz⟩ : ℕ) : ℤ) = 1 := (he z hz).trans hline
    exact_mod_cast h
  refine cubicEulerConclusion_of_inputs V A hA φ deg hφ hunit hdeg2 hdeg hms L ee z hz
    (fun j => ⟨_, hφP j⟩) (cubicEuler_poincare_powers F hF hhom hsmooth φ hφP)
    (cubicEuler_tangent_class F hF hhom hsmooth φ hφP)
    (cubicEuler_zero_class_powers F hF hhom hsmooth φ hφP)
    (fun β => e β) ?_ (fun β h => (EmbeddingLike.map_eq_zero_iff).mp h) hDℓ
    (fun β h => e.injective (h.trans hDℓ.symm))
    (cubicEuler_primitive_degree_four F hF hhom hsmooth)
  intro β
  haveI : IsProjective V.structureMap := V.projective
  haveI : IsProper V.structureMap := IsProjective.isProper
  obtain ⟨w, hmem, rfl⟩ := effectiveClass_exists_rep V.structureMap β
  exact (cubicEuler_tangent_degree F hF hhom hsmooth w hmem).trans
    (congrArg (fun t : ℤ => 3 * t) (he w hmem).symm)

end HodgeAtoms
