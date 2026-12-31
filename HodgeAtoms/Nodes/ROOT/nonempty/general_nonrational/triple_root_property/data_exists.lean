module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.total_cohomology_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.ordered_hodge_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.homogeneous_basis_with_unit
public import Mathlib.CategoryTheory.Triangulated.Subcategory

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Data as quantified in property `P` exist for every smooth connected projective complex
variety: an ample invertible sheaf, a rational Hodge basis of `A_Y` ordered as unit, then the
degree-2 classes, then classes of degree at least 4, and a basis of total complex
cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_property.data_exists"]
theorem tripleRootProperty_data_exists
    (Y : SmoothProjectiveComplexVariety) [ConnectedSpace Y.scheme] :
    ∃
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    , True := by
  letI : Y.scheme.Over (Spec ↧ℂ) := ⟨Y.structureMap⟩
  letI : IsGrothendieckProjective (Y.scheme ↘ Spec ↧ℂ) :=
    smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨A, hA⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  obtain ⟨L, ⟨e⟩⟩ := exists_total_cohomology_basis Y
  obtain ⟨ι, hι, φ₀, p, hφ₀, i₀, hunit₀, hzero⟩ :=
    existsHomogeneousHodgeBasisWithUnit Y
  letI : Fintype ι := hι
  obtain ⟨s, m, hms, _, _, φ, _, deg, _, hφ, hunit, hdeg2, hdeg⟩ :=
    existsOrderedHodgeBasis Y φ₀ p hφ₀ i₀ hunit₀ hzero
  exact ⟨A, hA, s, m, hms, φ, deg, hφ, hunit, hdeg2, hdeg, L, e, True.intro⟩

end HodgeAtoms
