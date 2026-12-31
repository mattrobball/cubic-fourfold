module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.grothendieck_iso

public noncomputable section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w w'

namespace HodgeAtoms.Stack

/-- A morphism conjugated by transports on both sides of a square, with the identities of the
associators, commutes when the two morphisms are heterogeneously equal. -/
private theorem comp_eqToHom_square {C : Type*} [Category* C] {X Y Z W V X' : C} (a : X ⟶ Y)
    (u : Y ⟶ Z) (v : Z ⟶ W) (u' : X ⟶ V) (v' : V ⟶ X') (b : X' ⟶ W)
    (hu : ∃ h, u = eqToHom h) (hv : ∃ h, v = eqToHom h) (hu' : ∃ h, u' = eqToHom h)
    (hv' : ∃ h, v' = eqToHom h) (hab : HEq a b) :
    a ≫ 𝟙 _ ≫ u ≫ 𝟙 _ ≫ v ≫ 𝟙 _ = (𝟙 _ ≫ u' ≫ 𝟙 _ ≫ v' ≫ 𝟙 _) ≫ b := by
  obtain ⟨rfl, rfl⟩ := hu
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl⟩ := hu'
  obtain ⟨rfl, rfl⟩ := hv'
  cases hab
  simp

/-- A square of natural transformations of functors into categories, commuting up to
isomorphisms compatible with the transition functors, gives a modification isomorphism between
the composites of the induced strong transformations with the same components. -/
theorem exists_mapNatTransSquareIso {Γ : Type u} [Category.{v} Γ] {f₀ f₁ f₂ f₃ : Γ ⥤ Cat.{w, w'}}
    (k : f₀ ⟶ f₁) (q : f₁ ⟶ f₃) (r : f₀ ⟶ f₂) (t : f₂ ⟶ f₃)
    (ε : ∀ x : Γ, k.app x ≫ q.app x ≅ r.app x ≫ t.app x)
    (hε : ∀ {x y : Γ} (φ : x ⟶ y) (Φ : f₀.obj x),
      HEq ((ε y).hom.toNatTrans.app ((f₀.map φ).toFunctor.obj Φ))
        ((f₃.map φ).toFunctor.map ((ε x).hom.toNatTrans.app Φ))) :
    ∃ σ : (𝟭 Cat.{w, w'}).toPseudofunctor'.mapNatTrans k ≫
          (𝟭 Cat.{w, w'}).toPseudofunctor'.mapNatTrans q ≅
        (𝟭 Cat.{w, w'}).toPseudofunctor'.mapNatTrans r ≫
          (𝟭 Cat.{w, w'}).toPseudofunctor'.mapNatTrans t,
      ∀ x, σ.hom.as.app x = (ε x.as).hom :=
  ⟨Pseudofunctor.StrongTrans.isoMk (fun x => ε x.as) (fun {a b} m => by
    apply Cat.Hom₂.ext
    refine NatTrans.ext (funext fun Φ => ?_)
    obtain ⟨_, e1⟩ := idCat_isoMapOfCommSq_hom_app (CommSq.mk (k.naturality m.as)).toLoc Φ
    obtain ⟨_, e2⟩ := idCat_isoMapOfCommSq_hom_app (CommSq.mk (r.naturality m.as)).toLoc Φ
    obtain ⟨_, e3⟩ := idCat_isoMapOfCommSq_hom_app (CommSq.mk (q.naturality m.as)).toLoc
      ((k.app a.as).toFunctor.obj Φ)
    obtain ⟨_, e4⟩ := idCat_isoMapOfCommSq_hom_app (CommSq.mk (t.naturality m.as)).toLoc
      ((r.app a.as).toFunctor.obj Φ)
    exact comp_eqToHom_square
      ((ε b.as).hom.toNatTrans.app ((f₀.map m.as).toFunctor.obj Φ))
      ((t.app b.as).toFunctor.map
        (((𝟭 Cat.{w, w'}).toPseudofunctor'.isoMapOfCommSq
          (CommSq.mk (r.naturality m.as)).toLoc).hom.toNatTrans.app Φ))
      (((𝟭 Cat.{w, w'}).toPseudofunctor'.isoMapOfCommSq
        (CommSq.mk (t.naturality m.as)).toLoc).hom.toNatTrans.app ((r.app a.as).toFunctor.obj Φ))
      ((q.app b.as).toFunctor.map
        (((𝟭 Cat.{w, w'}).toPseudofunctor'.isoMapOfCommSq
          (CommSq.mk (k.naturality m.as)).toLoc).hom.toNatTrans.app Φ))
      (((𝟭 Cat.{w, w'}).toPseudofunctor'.isoMapOfCommSq
        (CommSq.mk (q.naturality m.as)).toLoc).hom.toNatTrans.app ((k.app a.as).toFunctor.obj Φ))
      ((f₃.map m.as).toFunctor.map ((ε a.as).hom.toNatTrans.app Φ))
      ⟨_, (congrArg (t.app b.as).toFunctor.map e2).trans (eqToHom_map _ _)⟩ ⟨_, e4⟩
      ⟨_, (congrArg (q.app b.as).toFunctor.map e1).trans (eqToHom_map _ _)⟩ ⟨_, e3⟩
      (hε m.as Φ)), fun _ => rfl⟩

end HodgeAtoms.Stack
