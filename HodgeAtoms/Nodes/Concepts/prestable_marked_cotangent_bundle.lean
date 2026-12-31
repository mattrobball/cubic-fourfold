module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Functoriality
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.DifferentialSections
import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
public import StacksFrontier.Topology.Sheaves.Modules.Differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.scheme_section_cotangent_is_invertible
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import Mathlib.RingTheory.Kaehler.Basic
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base

import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.chart_descent
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.representation_of_charts
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms.Stack

universe u

variable {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)

set_option quotPrecheck false in
local notation "Curves" => (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)

/-- The relative cotangent at the marked section is the representing line on
the prestable stack: its pullbacks to schematic test families identify compatibly with
`σᵢ^* Ω` via `gwMarkedSectionCotangentLine`, it represents affine first-order lifts
functorially, and its big fppf module is determined up to isomorphism. -/
@[blueprint "prestable_marked_cotangent_bundle"]
theorem prestableMarkedCotangentBundle : ∃ L : StackFiniteLocallyFreeModule Curves,
    IsPrestableMarkedCotangentRepresentation i hG hS L ∧
      (∃ α : ∀ (x : (markedCurveStack.{u} n).CoGrothendieck)
          (P : PointedPrestableFamily x.base n)
          (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total),
          e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom →
          (∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom) →
          ((L.pullback x).obj ≅ gwMarkedSectionCotangentLine.{u} P.toBase (P.marking i)),
        ∀ (x y : (markedCurveStack.{u} n).CoGrothendieck) (t : x ⟶ y)
          (P : PointedPrestableFamily x.base n)
          (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total)
          (heBase : e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom)
          (heMark : ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom)
          (Q : PointedPrestableFamily y.base n)
          (e' : (familyOf y.fiber).space.left.obj ≅ yoneda.obj Q.total)
          (he'Base : e'.hom ≫ yoneda.map Q.toBase = (familyOf y.fiber).space.hom.hom)
          (he'Mark : ∀ j, yoneda.map (Q.marking j) ≫ e'.inv = ((familyOf y.fiber).marking j).hom)
          (φ : P.total ⟶ Q.total),
          e.hom ≫ yoneda.map φ =
            (familyHom t.fiber).left.hom ≫
              pullback.fst (familyOf y.fiber).space.hom.hom (AlgSpace.ofScheme.map t.base).hom ≫
              e'.hom →
          ∀ (hπ : φ ≫ Q.toBase = P.toBase ≫ t.base)
            (hσ : P.marking i ≫ φ = t.base ≫ Q.marking i),
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (L.pullback y)).symm ≫
            (stackFiniteLocallyFree_trans L t).hom.hom ≫ (α x P e heBase heMark).hom =
            (Scheme.Modules.pullback t.base).map (α y Q e' he'Base he'Mark).hom ≫
              schemeSectionCotangentPullback Q.toBase (Q.marking i) P.toBase (P.marking i)
                t.base φ t.base hπ hσ) ∧
      ∀ M, IsPrestableMarkedCotangentRepresentation i hG hS M → Nonempty (L.carrier ≅ M.carrier) := by
  obtain ⟨L, hrank, hcharts⟩ := prestableMarkedCotangentChartDescent i hG hS
  have hrep := prestableMarkedCotangentRepresentation_of_charts i hG hS L hrank hcharts
  exact ⟨L, hrep, hcharts, fun _ hM ↦
    isPrestableMarkedCotangentRepresentation_unique i hG hS hrep hM⟩

end HodgeAtoms.Stack
