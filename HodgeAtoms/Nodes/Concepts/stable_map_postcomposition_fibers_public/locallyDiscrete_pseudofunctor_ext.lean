module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}






end TargetPresheafAction



section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}












/-- Extensionality for `Cat`-valued pseudofunctors on a locally discrete category. -/
theorem locallyDiscrete_pseudofunctor_ext {D : Type*} [Category D]
    {P Q : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
    (hobj : P.obj = Q.obj)
    (hmap : ∀ {a b : LocallyDiscrete D} (f : a ⟶ b), HEq (P.map f) (Q.map f))
    (hmapId : ∀ (a : LocallyDiscrete D), HEq (P.mapId a).hom (Q.mapId a).hom)
    (hmapComp : ∀ {a b c : LocallyDiscrete D} (f : a ⟶ b) (g : b ⟶ c),
      HEq (P.mapComp f g).hom (Q.mapComp f g).hom) : P = Q := by
  rcases P with ⟨⟨toStruct₁, map₂_id₁, map₂_comp₁⟩, mapId₁, mapComp₁, w₁, w₂, w₃, w₄, w₅⟩
  rcases Q with ⟨⟨toStruct₂, map₂_id₂, map₂_comp₂⟩, mapId₂, mapComp₂, _, _, _, _, _⟩
  rcases toStruct₁ with ⟨⟨obj₁, map₁⟩, map₂₁⟩
  rcases toStruct₂ with ⟨⟨obj₂, map₂⟩, map₂₂⟩
  dsimp only at hobj hmap hmapId hmapComp
  subst hobj
  have hmap' : @map₁ = @map₂ := by
    funext a b f
    exact eq_of_heq (hmap f)
  subst hmap'
  have hmap₂' : @map₂₁ = @map₂₂ := by
    funext a b f g α
    have hfg : f = g := Discrete.ext (Discrete.eq_of_hom α)
    subst hfg
    have hα : α = 𝟙 f := Subsingleton.elim _ _
    subst hα
    exact (map₂_id₁ f).trans (map₂_id₂ f).symm
  have hmapId' : @mapId₁ = @mapId₂ := by
    funext a
    exact Iso.ext (eq_of_heq (hmapId a))
  have hmapComp' : @mapComp₁ = @mapComp₂ := by
    funext a b c f g
    exact Iso.ext (eq_of_heq (hmapComp f g))
  subst hmap₂'
  subst hmapId'
  subst hmapComp'
  rfl


















end ActionConstructions

end HodgeAtoms
