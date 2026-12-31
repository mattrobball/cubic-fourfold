module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import Mathlib.RingTheory.Complex
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.hodge_spaces
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part_public.cubicEulerConclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
public import Hironaka.Manifold.DisjointUnion.Defs
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Data.Sigma.Interval
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical ContDiff Manifold

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- For a smooth cubic fourfold `X` over `ℂ` with rational Hodge-rank-one hypothesis,
the small quantum matrix of multiplication by the hyperplane class `P` on the five
dimensional ambient Hodge subspace `A_X` (basis `1, P, P^2, P^3, P^4`) at zero bulk,
and its vanishing on the one dimensional primitive piece `V_X = H^{3,1}(X)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix"]
theorem cubicSmallQuantumMatrix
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
    ∀ (A : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme) (hA : IsAmple V.scheme A),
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
          ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val))) ∧
      ∃ (z : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V.scheme)
        (hz : QuotientAddGroup.mk z ∈ effectiveNumericalCurveClasses V.structureMap),
        _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap OX z = 1 ∧
        ∃ e : (effectiveNumericalCurveClasses V.structureMap) ≃+ ℕ,
          (∀ (w : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V.scheme)
            (hw : QuotientAddGroup.mk w ∈ effectiveNumericalCurveClasses V.structureMap),
            ((e ⟨QuotientAddGroup.mk w, hw⟩ : ℕ) : ℤ) =
              _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap OX w) ∧
          (∀ d : ℕ,
            ((e.symm d :
              _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V.scheme ⧸
                (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme,
                  (_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L).ker)) =
              d • QuotientAddGroup.mk z)) ∧
        ∀ (φ : Module.Basis (Fin 5) ℂ (hodgeClassSpaces V).1.1) (deg : Fin 5 → ℕ)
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
          (hdegpow : ∀ j, deg j = 2 * j.val)
          (hms : (1:ℕ) ≤ 4)
          (L : ℕ)
          (ee : Module.Basis (Fin (L + 1)) ℂ
            (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) n)),
          cubicEulerConclusion V A hA φ deg hφ hunit hdeg2 hdeg hms L ee z hz := by
  intro Yoh V X i P power powerU OX hHdg A hA
  obtain ⟨hA5, hV1, hVeq, hbasis⟩ := cubicSmallQuantumHodgeSpaces F hF hhom hsmooth hHdg
  obtain ⟨ℓ, hℓ, hind, hcontain, -⟩ := lineExistsAndDegree F hF hhom hsmooth
  obtain ⟨hcurve, -, e, he, hline⟩ := curve_classes F hF hhom hsmooth
  obtain ⟨x, hx, -, hdeg1, hmul⟩ := hline ℓ hℓ hind hcontain
  have hVproj : IsProjective V.structureMap := cubicHypersurface_isProjective F hF hhom hsmooth
  have hVproper : IsProper V.structureMap := IsProjective.isProper (f := V.structureMap)
  have hz := curveCycle_mem_effectiveNumericalCurveClasses V.structureMap x hx
  refine ⟨hA5, hV1, hVeq, hbasis, _, hz, hdeg1, e, he, hmul, ?_⟩
  · intro φ deg hφ hφP hunit hdeg2 hdeg hdegpow hms L ee
    exact cubicSmallQuantumEulerPart F hF hhom hsmooth A hA φ deg hφ hφP hunit hdeg2 hdeg
      hdegpow hms L ee _ hz hdeg1

end HodgeAtoms
