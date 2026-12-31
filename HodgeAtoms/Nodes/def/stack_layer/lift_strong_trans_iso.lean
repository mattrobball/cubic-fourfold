module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Universe lift of an isomorphism of strong transformations

An isomorphism `α : η ≅ ξ` of strong transformations `F ⟶ G` into `Cat.{0,1}` induces
`liftStrongTransIso α : liftStrongTrans η ≅ liftStrongTrans ξ` by applying `catULift.map₂Iso`
componentwise.
-/

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Lowering preserves composition in a universe-lifted `Cat` fiber. -/
lemma catULift_comp_down {B : Type*} [Bicategory B]
    (F : B ⥤ᵖ Cat.{0, 1}) (a : B) {x y z : (F.comp catULift.{1}).obj a}
    (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).down = f.down ≫ g.down := rfl

/-- Lowering the naturality hom of `liftStrongTrans η` recovers the naturality hom of `η`. -/
lemma liftStrongTrans_naturality_hom_down {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Cat.{0, 1}} (η : F ⟶ G) {a b : B} (f : a ⟶ b) (x : F.obj a) :
    (((liftStrongTrans.{1} η).naturality f).hom.toNatTrans.app x).down =
      (η.naturality f).hom.toNatTrans.app x := by
  change (𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app x ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

/-- For a bicategory `B`, pseudofunctors `F, G : B ⥤ᵖ Cat.{0, 1}`, and a strong-transformation
isomorphism `α : η ≅ ξ`, the induced isomorphism `liftStrongTrans.{1} η ≅ liftStrongTrans.{1} ξ`
whose component at `t` is `catULift.map₂Iso` applied to the component of `α` at `t`.

`abbrev` (not `def`): transparent so callers can reduce components to `catULift.map₂Iso`
of the component of `α`, matching the former private copy in `cartesian_slice_comparison`. -/
abbrev liftStrongTransIso {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Cat.{0, 1}} {η ξ : F ⟶ G} (α : η ≅ ξ) :
    liftStrongTrans.{1} η ≅ liftStrongTrans.{1} ξ :=
  Pseudofunctor.StrongTrans.isoMk
    (fun t => catULift.map₂Iso
      { hom := α.hom.as.app t
        inv := α.inv.as.app t
        hom_inv_id := congrArg (fun m => m.as.app t) α.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app t) α.inv_hom_id })
    (fun {a b} f => by
      apply Cat.Hom₂.ext
      ext z
      apply ULift.ext
      have h : (α.hom.as.app b).toNatTrans.app ((F.map f).toFunctor.obj z) ≫
            (ξ.naturality f).hom.toNatTrans.app z =
          (η.naturality f).hom.toNatTrans.app z ≫
            (G.map f).toFunctor.map ((α.hom.as.app a).toNatTrans.app z) := by
        have h0 := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom α.hom f z
        first
          | exact h0
          | (erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
              Pseudofunctor.StrongTrans.naturalityObjIso_hom] at h0
             exact h0)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
      rw [catULift_comp_down G b, catULift_comp_down G b,
        liftStrongTrans_naturality_hom_down ξ f z,
        liftStrongTrans_naturality_hom_down η f z]
      exact h)

end HodgeAtoms.Stack
