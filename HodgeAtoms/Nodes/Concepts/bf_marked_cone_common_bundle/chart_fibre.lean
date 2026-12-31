module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack_hom_t
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartMorphism.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A morphism in the chart fibre preserves the point of the scheme total space. -/
theorem bundleChartMorphism_left_of_fibre {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {d : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d E)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) X)
    {S : Scheme.{u}}
    {z w : CategoricalPullback (V.proj.app ⟨op S⟩).toFunctor (t.app ⟨op S⟩).toFunctor}
    (g : z ⟶ w) :
    let a := fun c : CategoricalPullback (V.proj.app ⟨op S⟩).toFunctor (t.app ⟨op S⟩).toFunctor =>
      (ι X.toSchPseudofunctor S).map c.iso.hom ≫ (map t).map (schemeStackHomT S c.snd.down.as)
    (bundleChartMorphism V (y := ⟨S, z.fst⟩) (a z)).left =
      (bundleChartMorphism V (y := ⟨S, w.fst⟩) (a w)).left := by
  intro a
  let β := (ι V.total.toSchPseudofunctor S).map g.fst
  let m := (map V.proj).map β
  have hs {v v' : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩} (l : v ⟶ v') :
      (ι (schemeStack T).toSchPseudofunctor S).map l ≫ schemeStackHomT S v'.down.as =
        schemeStackHomT S v.down.as := by
    have he : v = v' := (Pseudofunctor.ofPresheaf.objEquiv _).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom l)
    subst v'
    have hl : l = 𝟙 v := Subsingleton.elim (show v.down ⟶ v.down from l) (𝟙 v.down)
    rw [hl]
    exact (congrArg (fun z => z ≫ schemeStackHomT S v.down.as)
      ((ι (schemeStack T).toSchPseudofunctor S).map_id v)).trans (Category.id_comp _)
  have hm : m ≫ a w = a z := by
    dsimp only [m, β, a]
    erw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, ← Category.assoc,
      ← Functor.map_comp, g.w, Functor.map_comp, Category.assoc,
      ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, ← Functor.map_comp, hs]
  let φ := bundleChartMorphism V (y := ⟨S, w.fst⟩) (a w)
  have hw := (bundleChartMorphism_eq_iff V (y := ⟨S, w.fst⟩) (a w) φ).mp rfl
  have hn : V.universal.1 (op ⟨S, z.fst⟩) =
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map m.op
        (bundleChartSection E (a w) φ) := by
    rw [← hw]
    exact (V.universal.2 β.op).symm
  have hc := (bundleChartMorphism_eq_iff V (y := ⟨S, z.fst⟩) (m ≫ a w) _).mpr
    (hn.trans (map_bundleChartSection E m (a w) φ))
  have hl := congrArg Over.Hom.left hc
  rw [← hm]
  exact hl.trans (Category.id_comp φ.left)

end HodgeAtoms.Stack
