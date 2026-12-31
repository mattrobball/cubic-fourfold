module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.Algebra.Category.Grp.Basic

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- Transport of vanishing along an isomorphism of indexing objects: let `C` be a category,
`Z : Cᵒᵖ ⥤ Type w` a subterminal presheaf of sets, `M : Cᵒᵖ ⥤ AddCommGrpCat.{w}` a presheaf
of abelian groups, and `σ : Z ⟶ M ⋙ forget` a morphism from `Z` to the underlying presheaf
of sets of `M`. For an isomorphism `e : X ≅ Y` in `C`, if the section evaluated at
`zX : Z.obj (op X)` vanishes and `Z` is subterminal (each value has at most one element,
so `Z.map (op e.hom) zY = zX` for any `zY`), then the section evaluated at
`zY : Z.obj (op Y)` also vanishes. -/
@[blueprint "sigma_vanishing_transport_etale_site_iso"]
theorem sigma_vanishing_transport_etale_site_iso
    {C : Type u} [Category.{v} C]
    (Z : Cᵒᵖ ⥤ Type w) (hZ : ∀ X : Cᵒᵖ, Subsingleton (Z.obj X))
    (M : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (σ : Z ⟶ M ⋙ CategoryTheory.forget AddCommGrpCat.{w})
    {X Y : C} (e : X ≅ Y)
    (zX : Z.obj (op X)) (zY : Z.obj (op Y))
    (h : σ.app (op X) zX = (0 : (M.obj (op X) : Type w))) :
    σ.app (op Y) zY = (0 : (M.obj (op Y) : Type w)) := by
  haveI : Subsingleton (Z.obj (op X)) := hZ (op X)
  have hz : Z.map (op e.hom) zY = zX := Subsingleton.elim _ _
  have hnat : (M ⋙ CategoryTheory.forget AddCommGrpCat.{w}).map (op e.hom) (σ.app (op Y) zY)
      = σ.app (op X) (Z.map (op e.hom) zY) := by
    have h := congrArg (fun m => m zY) (σ.naturality (op e.hom))
    exact h.symm
  have h0 : (M ⋙ CategoryTheory.forget AddCommGrpCat.{w}).map (op e.hom) (σ.app (op Y) zY)
      = (0 : (M.obj (op X) : Type w)) := by
    rw [hnat, hz, h]
  have hinj : ∀ (a b : (M.obj (op Y) : Type w)),
      M.map (op e.hom) a = M.map (op e.hom) b → a = b := by
    intro a b hab
    have hleft : ∀ x : (M.obj (op Y) : Type w),
        M.map (op e.inv) (M.map (op e.hom) x) = x := by
      intro x
      have hcomp : M.map (op e.hom) ≫ M.map (op e.inv) = 𝟙 (M.obj (op Y)) := by
        rw [← CategoryTheory.Functor.map_comp]
        have h1 : op e.hom ≫ op e.inv = 𝟙 (op Y) := e.op.hom_inv_id
        rw [h1, CategoryTheory.Functor.map_id]
      have h := congrArg (fun m => m x) hcomp
      exact h
    calc a = M.map (op e.inv) (M.map (op e.hom) a) := (hleft a).symm
      _ = M.map (op e.inv) (M.map (op e.hom) b) := by rw [hab]
      _ = b := hleft b
  have hzero : M.map (op e.hom) (σ.app (op Y) zY)
      = M.map (op e.hom) (0 : (M.obj (op Y) : Type w)) := by
    have hbridge : M.map (op e.hom) (σ.app (op Y) zY)
        = (M ⋙ CategoryTheory.forget AddCommGrpCat.{w}).map (op e.hom) (σ.app (op Y) zY) := rfl
    rw [map_zero, hbridge, h0]
  exact hinj _ _ hzero

end HodgeAtoms.Stack
