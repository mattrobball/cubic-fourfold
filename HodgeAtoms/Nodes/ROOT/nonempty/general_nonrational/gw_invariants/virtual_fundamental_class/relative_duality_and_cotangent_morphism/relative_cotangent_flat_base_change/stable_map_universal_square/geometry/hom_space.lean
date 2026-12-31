module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_space.finite_presentation
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The relative Hom functor of a marked prestable curve family into a smooth projective
complex variety is represented by an algebraic space over the base. -/
@[blueprint "stable_map_square_geometry_hom_space"]
theorem stableMapSquare_geometry_homSpace
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (D : MarkedCurveFamily T n) :
    let tests := Over.post (X := T) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
    let d := D.space.hom.hom
    let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
    let target := Over.mk (yoneda.map Y.structureMap)
    ∃ (H : Over (yoneda.obj T)),
      IsAlgebraicSpace H.left ∧
        Nonempty (tests.op ⋙ yoneda.obj H ≅ domains.op ⋙ yoneda.obj target) := by
  intro tests d domains target
  obtain ⟨H, hH, -, i⟩ := stableMapSquare_homSpace_lfp Y n T g D
  exact ⟨H, hH, i⟩

end HodgeAtoms.Stack
