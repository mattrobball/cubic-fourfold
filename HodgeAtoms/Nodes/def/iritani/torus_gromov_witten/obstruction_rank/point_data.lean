module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Sites.Point.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

/-- An etale chart, at a geometric point `ξ : Spec K ⟶ Y`, of a map `f : Y ⟶ Z` of algebraic
spaces, on which `f` is smooth of relative dimension `r`: schemes `source` and `target`, etale over
`Y` and over `Z`, a map between them over `f` that is smooth of relative dimension `r`, and a lift
of `ξ` to `source`. -/
@[blueprint "torus_gromov_witten.space_hom_dimension_chart"]
structure SpaceHomDimensionChart {Y Z : AlgSpace.{u}} (f : Y ⟶ Z) {K : Type u} [Field K]
    (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ Y) (r : ℕ) where
  /-- The source of the chart. -/
  source : Scheme.{u}
  /-- The target of the chart. -/
  target : Scheme.{u}
  /-- The etale map from the source of the chart. -/
  sourceMap : AlgSpace.ofScheme.obj source ⟶ Y
  /-- The etale map from the target of the chart. -/
  targetMap : AlgSpace.ofScheme.obj target ⟶ Z
  source_etale : IsEtaleSpaceHom sourceMap
  target_etale : IsEtaleSpaceHom targetMap
  /-- `f` on the chart. -/
  chart : source ⟶ target
  smooth : SmoothOfRelativeDimension r chart
  comm : sourceMap ≫ f = AlgSpace.ofScheme.map chart ≫ targetMap
  /-- The lift of the geometric point. -/
  lift : Spec (CommRingCat.of K) ⟶ source
  lift_comp : AlgSpace.ofScheme.map lift ≫ sourceMap = ξ

/-- A point `q` of the total small etale site of a semisimplicial algebraic space `D` lies over a
geometric point `ξ : Spec K ⟶ D_n`: `q` has an element over every etale neighbourhood of `ξ` in
`D_n`, that is, over every algebraic space etale over `D_n` to which `ξ` lifts. -/
@[blueprint "torus_gromov_witten.is_total_site_point_over"]
structure IsTotalSitePointOver {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (q : (SimplicialSpaceEtaleSite.topology D).Point) (n : SemiSimplexCategoryᵒᵖ)
    {K : Type u} [Field K] (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ D.obj n) :
    Prop where
  nonempty_fiber : ∀ (O : AlgSpace.{u}) (h : O ⟶ D.obj n) (hh : IsEtaleSpaceHom h)
    (l : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ O), l ≫ h = ξ →
    Nonempty (q.fiber.obj (⟨{ left := O, right := n, hom := h }, hh⟩ : SimplicialSpaceEtaleSite D))

end HodgeAtoms.Stack
