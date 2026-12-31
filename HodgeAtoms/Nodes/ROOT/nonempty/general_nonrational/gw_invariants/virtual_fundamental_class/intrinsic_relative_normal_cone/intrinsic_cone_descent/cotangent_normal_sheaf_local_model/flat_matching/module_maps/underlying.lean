module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The comparison map of two equal functors to sheaves of types is the identity on sections. -/
theorem eqToIso_sheaf_apply {D : Type 2} [Category.{1} D] {C : Type 1} [Category.{1} C]
    {J : GrothendieckTopology C} {F₁ F₂ : D ⥤ Sheaf J (Type 1)} {h : F₁ = F₂} {M : D} {U : Cᵒᵖ}
    {x : (F₁.obj M).obj.obj U} {y : (F₂.obj M).obj.obj U} (hxy : HEq x y) :
    ((eqToIso h).hom.app M).hom.app U x = y := by
  subst h
  exact eq_of_heq hxy

/-- Replace the argument and the value of a map by equal ones. -/
theorem map_eq_of_eq {A B : Type 1} {f : A → B} {a : A} {b : B} (h : f a = b) (x : A) (y : B)
    (hx : a = x) (hy : b = y) : f x = y := by
  rw [← hx, ← hy]
  exact h

/-- To compare Zariski sections on an open of the chart under a morphism of modules on the
slice it suffices to compare them as sections on the slice. -/
theorem eq_of_chartSlice_map {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (chart : RelativeConeEmbeddingChart p)
    {M M' : SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over
      (normalSheafChartEtaleObject chart).object))} (g : M ⟶ M') (W : chart.U.Opens) :
    let Z := normalSheafChartEtaleObject chart
    let T := normalChartSliceModules hX Z.object
    let U := chart.U
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    let B := (sliceChartFunctor hX Z.object).obj (G.obj W)
    let eps := etaleZariskiRingedToposMorphism U
    ∀ (x : (schemeEtaleZariskiModulePresheaf U (T.obj M)).obj (op W))
      (y : (schemeEtaleZariskiModulePresheaf U (T.obj M')).obj (op W)),
      g.val.app (op B) (show M.val.obj (op B) from x) = (show M'.val.obj (op B) from y) →
      ((Sheaf.moduleDirectImage eps).map (T.map g)).val.app
        (op (AsSmall.equiv.functor.obj W)) x = y := by
  exact fun x y h => h

end HodgeAtoms.Stack
