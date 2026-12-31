module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.hodge_of_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.total_cohomology_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.star_contradiction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.unit_input
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.power_inputs
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.Complex.Convex
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Sigma.Interval
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Order.Separable
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Separation.Sigma

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- A smooth cubic fourfold `X ⊂ P⁵_ℂ` with Noether–Lefschetz general hyperplane
class (the rational Hodge-rank-one hypothesis `H⁴(X, ℚ) ∩ H²,²(X, ℂ) = ℚ · P²`)
does not have the Euler triple-root property `P`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property"]
theorem cubicFailsProperty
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
    letI : IsProjective X.hom :=
      cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass X i
    let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
    let T := TopCat.of V.analyticPoint
    let HQU : ℕ → Type := fun n ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
    let pure : ∀ p : ℕ, HodgeStructure.Pure (HQU (2 * p)) (2 * p) := fun p ↦
      (pureHodgeStructureDegree V p)
    let Hdg : ∀ p : ℕ, Submodule ℚ (HQU (2 * p)) := fun p ↦
      HodgeStructure.Pure.hodgeClasses p (pure p)
    let powerU : ∀ a : ℕ, HQU (2 * a) := fun a ↦ by
      have h := (actualComplexPointSingularCohomologyULiftIso X ℚ (2 * a)).inv (power a)
      exact h
    (Hdg 2 = Submodule.span ℚ {powerU 2}) →
    ¬ TripleRootProperty V := by
  intro Yoh V X i P power T HQU pure Hdg powerU hHdg hTriple
  obtain ⟨A, hA⟩ : ∃ A : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme,
      IsAmple V.scheme A := by
    let _ : V.scheme.Over (Spec (.of ℂ)) := ⟨V.structureMap⟩
    let _ : IsGrothendieckProjective (V.scheme ↘ Spec (.of ℂ)) :=
      Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective V
    exact projectiveHasAmpleInvertibleSheaf ℂ V.scheme
  obtain ⟨L, ⟨ee⟩⟩ := exists_total_cohomology_basis V
  have hQuantum := cubicSmallQuantumMatrix F hF hhom hsmooth hHdg A hA
  obtain ⟨h5, h1, hVX, ⟨b, hb⟩, z, hz, hz1, e, he, hed, hall⟩ := hQuantum
  have hLines := line_counts F hF hhom hsmooth
  obtain ⟨ℓ', hℓ', hPne, ⟨h18, h45⟩, -⟩ := hLines
  have hmemb : ∀ j : Fin 5, powerU j.val ∈
      HodgeStructure.Pure.hodgeClasses j.val (pureHodgeStructureDegree V j.val) := by
    intro j
    apply mem_hodgeClasses_of_lof_mem_ambient V j.val
    have := (b j).2
    rw [hb j] at this
    exact this
  have : AlgebraicGeometry.Smooth X.hom := hsmooth
  have : IsProjective X.hom :=
    cubicHypersurface_isProjective F hF hhom hsmooth
  have : IsProper X.hom := IsProjective.isProper (f := X.hom)
  let deg : Fin 5 → ℕ := fun j => 2 * j.val
  have hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree V p)),
      deg j = 2 * p ∧
        (b j).val = DirectSum.of _ (2 * p)
          ((complexCoefficients V.analyticPoint (2 * p)).1.1 a) :=
    fun j => ⟨j.val, ⟨powerU j.val, hmemb j⟩, rfl, hb j⟩
  have hunit : (b 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of V.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of V.analyticPoint))) :=
    (hb 0).trans (congrArg _ (complexCoefficients_cupPower_zero X P))
  have hdeg2 : ∀ i : Fin 5, 1 ≤ i.val → i.val ≤ 1 → deg i = 2 := by
    intro i h1 h2
    simp only [deg]
    omega
  have hdeg : ∀ i : Fin 5, 1 < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k :=
    fun i hi => ⟨i.val, hi, rfl⟩
  have hdegpow : ∀ j : Fin 5, deg j = 2 * j.val := fun _ => rfl
  have hms : (1 : ℕ) ≤ 4 := by norm_num
  have hconcl := hall b deg hφ hb hunit hdeg2 hdeg hdegpow hms L ee
  refine not_tripleRootProperty_of_eulerConclusion V A hA b deg hφ hunit hdeg2 hdeg hms L ee
    z hz hconcl hdegpow h1 ?_ hTriple
  have hℓ : ℓ' = ⟨QuotientAddGroup.mk z, hz⟩ := by
    rw [hℓ']
    let e' := (curve_classes F hF hhom hsmooth).2.2.choose
    have hauto : ∀ f : ℕ ≃+ ℕ, f 1 = 1 := by
      intro f
      obtain ⟨n, hn⟩ := f.surjective 1
      have hmul : n * f 1 = 1 := by
        have h := map_nsmul f n 1
        simpa [hn] using h.symm
      exact Nat.eq_one_of_mul_eq_one_left hmul
    have hee : e (e'.symm 1) = 1 := hauto (e'.symm.trans e)
    have hsymm : e'.symm 1 = e.symm 1 :=
      e.injective (hee.trans (e.apply_symm_apply 1).symm)
    apply Subtype.ext
    exact (congrArg Subtype.val hsymm).trans ((hed 1).trans (one_smul _ _))
  subst hℓ
  intro T' HC' toPlain ℓ input
  have hvec : ∀ {α : Type} (x y w : α),
      ![x, y, w] = fun i : Fin 3 => if i = 0 then x else if i = 1 then y else w := by
    intro α x y w
    funext i
    fin_cases i <;> rfl
  let Pc : (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 2 :=
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint X))).1).inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint X))).1.2 2 ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1).hom).hom P
  have : IsProjective V.over.hom := V.projective
  have : Smooth V.over.hom := V.smooth
  have : IsProper V.over.hom := IsProjective.isProper (f := V.over.hom)
  have hcl : ∀ (r : ℕ) (y : HC' r), toPlain (DirectSum.of HC' r y) =
      DirectSum.lof ℂ ℕ _ r ((actualComplexPointSingularCohomologyULiftIso V.over ℂ r).hom.hom y) := by
    intro r y
    change DirectSum.lmap (fun i =>
      (actualComplexPointSingularCohomologyULiftIso V.over ℂ i).toLinearEquiv.toLinearMap)
      (DirectSum.lof ℂ ℕ HC' r y) = _
    rw [DirectSum.lmap_lof]
    rfl
  have hi : ∀ j : Fin 5, input j = DirectSum.lof ℂ ℕ _ (2 * j.val)
      ((singularCohomologyCupPower (K := ℂ) (TopCat.of (ComplexPoint X)) Pc).1 j.val) := by
    intro j
    change toPlain (b j).val = _
    rw [hb j]
    exact (hcl _ _).trans (congrArg _ (complexCoefficients_cupPower X P j.val))
  have hc1 : (singularCohomologyCupPower (K := ℂ) (TopCat.of (ComplexPoint X)) Pc).1 1 = Pc := by
    have h := (singularCohomologyCupPower (K := ℂ) (TopCat.of (ComplexPoint X)) Pc).2.2.2.1 1
    rw [pow_one] at h
    exact DirectSum.of_injective 2 h
  have hi1 : input 1 = DirectSum.lof ℂ ℕ _ 2 Pc :=
    (hi 1).trans (congrArg (DirectSum.lof ℂ ℕ _ 2) hc1)
  have hi2 : input 2 = DirectSum.lof ℂ ℕ _ 4
      ((singularCohomologyCupPower (K := ℂ) (TopCat.of (ComplexPoint X)) Pc).1 2) := hi 2
  have hi3 : input 3 = DirectSum.lof ℂ ℕ _ 6
      ((singularCohomologyCupPower (K := ℂ) (TopCat.of (ComplexPoint X)) Pc).1 3) := hi 3
  have hi4 : input 4 = DirectSum.lof ℂ ℕ _ 8
      ((singularCohomologyCupPower (K := ℂ) (TopCat.of (ComplexPoint X)) Pc).1 4) := hi 4
  have c1 : numericalPrimaryCorrelator V 3 ℓ ![input 1, input 2, input 4] = 18 := by
    rw [hi1, hi2, hi4, hvec]
    exact h18
  have c2 : numericalPrimaryCorrelator V 3 ℓ ![input 1, input 3, input 3] = 45 := by
    rw [hi1, hi3, hvec]
    exact h45
  change 2 * ((1 / 3 : ℂ) * numericalPrimaryCorrelator V 3 ℓ ![input 1, input 2, input 4]) +
    (1 / 3 : ℂ) * numericalPrimaryCorrelator V 3 ℓ ![input 1, input 3, input 3] ≠ 0
  rw [c1, c2]
  norm_num

end HodgeAtoms
