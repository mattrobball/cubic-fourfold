module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.actionAutOn
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r


/-- A presheaf of groups on `Sch/S` acting by target automorphisms on the base changes
`Y ×_S U ⟶ U`, compatibly with pullback along `S`-morphisms. -/
structure TargetPresheafAction {S Y : Scheme.{u}} (sY : Y ⟶ S)
    (𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}) where
  /-- The group action in each slice over `U`, on the target base change. -/
  action : ∀ (U : Over S), {A : Action (Over U.left) (𝒢.obj (op U)) //
    A.V = Over.mk (pullback.snd sY U.hom)}
  /-- The actions commute with base change and restriction of sections. -/
  action_pullback : ∀ {U' U : Over S} (a : U' ⟶ U) (g : 𝒢.obj (op U)),
    let f := (actionAutOn (action U).val (action U).property g).asIso.hom
    let f' := (actionAutOn (action U').val (action U').property (𝒢.map a.op g)).asIso.hom
    let p_a := pullback.map (pullback.snd sY U.hom) a.left sY U'.hom
      (pullback.fst sY U.hom) (𝟙 U'.left) U.hom (by simp [pullback.condition]) (by simp)
    pullback.map (pullback.snd sY U.hom) a.left (pullback.snd sY U.hom) a.left
      f.left (𝟙 U'.left) (𝟙 U.left) (by simpa using (Over.w f).symm) (by simp) ≫ p_a =
    p_a ≫ f'.left

namespace TargetPresheafAction







end TargetPresheafAction



section ActionConstructions































end ActionConstructions

end HodgeAtoms
