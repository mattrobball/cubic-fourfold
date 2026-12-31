module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}}
section PullMk

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}

lemma pullIdApp_mk_gen {T : Scheme.{u}} (g : T ⟶ S)
    (x : F.obj ⟨op (Over.mk g)⟩) :
    (HodgeAtoms.Stack.isoP (F := F) (𝟙 (Over.mk g)) x).hom ≫
        (SliceExtension.pullIdApp (F := F) (SliceExtension.mk (F := F) g x)).hom =
      (inclFibre (F := F) T g).map
        ((F.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app x) := by
  apply SliceExtension.hom_ext
  have hL : ((HodgeAtoms.Stack.isoP (F := F) (𝟙 (Over.mk g)) x).hom ≫
      (SliceExtension.pullIdApp (F := F) (SliceExtension.mk (F := F) g x)).hom).1 =
      Pseudofunctor.CoGrothendieck.cartesianLift x (𝟙 (Over.mk g)) := by
    erw [SliceExtension.comp_val, SliceExtension.pullIdApp_hom_val]
    exact HodgeAtoms.Stack.isoP_hom_fac (F := F) (𝟙 (Over.mk g)) x
  have hR : ((inclFibre (F := F) T g).map
      ((F.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app x)).1 =
      Pseudofunctor.CoGrothendieck.cartesianLift x (𝟙 (Over.mk g)) := by
    have hι : ((inclFibre (F := F) T g).map
        ((F.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app x)).1 =
        (Pseudofunctor.CoGrothendieck.ι F (Over.mk g)).map
          ((F.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app x) :=
      CategoryTheory.Functor.Fiber.inducedFunctor_comp_map
        (p := totalProj F) (S := T) (F := Pseudofunctor.CoGrothendieck.ι F (Over.mk g))
        (congrArg (fun G => G ⋙ Over.forget S)
          (Pseudofunctor.CoGrothendieck.comp_const F (Over.mk g))) _
    rw [hι]
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      exact Cat.Hom.hom_inv_id_toNatTrans_app (F.mapId ⟨op (Over.mk g)⟩) x
  exact hL.trans hR.symm

private lemma cancel_mid_gen {C : Type*} [Category* C] {W X Y Z : C}
    (a : W ⟶ X) (b : X ≅ Y) (c : Y ≅ Z) :
    (a ≫ b.hom ≫ c.hom) ≫ (c.inv ≫ b.inv) = a := by
  simp

lemma pullCompComponent_mk_gen {T₀ T₁ T₂ : Scheme.{u}} {g₀ : T₀ ⟶ S} {g₁ : T₁ ⟶ S}
    {g₂ : T₂ ⟶ S} (f₁ : Over.mk g₁ ⟶ Over.mk g₀) (f₂ : Over.mk g₂ ⟶ Over.mk g₁)
    (x : F.obj ⟨op (Over.mk g₀)⟩) :
    (HodgeAtoms.Stack.isoP (F := F) (f₂ ≫ f₁) x).hom ≫
        (SliceExtension.pullCompComponent (F := F) f₁.left f₂.left
          (SliceExtension.mk (F := F) g₀ x)).hom =
      (inclFibre (F := F) T₂ g₂).map
          ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) ≫
        (HodgeAtoms.Stack.isoP (F := F) f₂
          ((F.map f₁.op.toLoc).toFunctor.obj x)).hom ≫
        (SliceExtension.pull (F := F) f₂.left).map
          (HodgeAtoms.Stack.isoP (F := F) f₁ x).hom := by
  let a0 := SliceExtension.mk (F := F) g₀ x
  have s1 := HodgeAtoms.Stack.isoP_inv_fac (F := F) (f₂ ≫ f₁) x
  have s2 := SliceExtension.pullCompComponent_inv_fac (F := F) f₁.left f₂.left a0
  have s3 := SliceExtension.pullMap_fac (F := F) f₂.left
    (HodgeAtoms.Stack.isoP (F := F) f₁ x).inv
  have s4 := HodgeAtoms.Stack.isoP_inv_fac (F := F) f₂
    ((F.map f₁.op.toLoc).toFunctor.obj x)
  have s5 := HodgeAtoms.Stack.isoP_inv_fac (F := F) f₁ x
  let ψ : ((SliceExtension.pull (F := F) f₂.left).obj
        ((SliceExtension.pull (F := F) f₁.left).obj a0)).1 ⟶
      (⟨Over.mk g₀, x⟩ : Pseudofunctor.CoGrothendieck F) :=
    (SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).inv.1 ≫
      (HodgeAtoms.Stack.isoP (F := F) (f₂ ≫ f₁) x).inv.1 ≫
        Pseudofunctor.CoGrothendieck.cartesianLift x (f₂ ≫ f₁)
  have hψ_cart : ψ = _ :=
    (congrArg ((SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).inv.1 ≫ ·)
      s1).trans s2
  have : CategoryTheory.Functor.IsStronglyCartesian (totalProj F) (f₂.left ≫ f₁.left) ψ := by
    rw [hψ_cart]
    exact SliceExtension.cart_comp_isStronglyCartesian (F := F) f₁.left f₂.left a0
  have hψ_eq1 : ψ = ((SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).inv ≫
      (HodgeAtoms.Stack.isoP (F := F) (f₂ ≫ f₁) x).inv).1 ≫
        Pseudofunctor.CoGrothendieck.cartesianLift x (f₂ ≫ f₁) :=
    (Category.assoc _ _ _).symm
  have hψ_eq2 : ψ =
      ((SliceExtension.pull (F := F) f₂.left).map
          (HodgeAtoms.Stack.isoP (F := F) f₁ x).inv ≫
        (HodgeAtoms.Stack.isoP (F := F) f₂
          ((F.map f₁.op.toLoc).toFunctor.obj x)).inv).1 ≫
        Pseudofunctor.CoGrothendieck.cartesianLift
          ((F.map f₁.op.toLoc).toFunctor.obj x) f₂ ≫
          Pseudofunctor.CoGrothendieck.cartesianLift x f₁ := by
    rw [hψ_cart, ← s5, ← Category.assoc, ← s3, Category.assoc]
    erw [← s4]
    change _ = (((SliceExtension.pull (F := F) f₂.left).map
        (HodgeAtoms.Stack.isoP (F := F) f₁ x).inv).1 ≫
        (HodgeAtoms.Stack.isoP (F := F) f₂
          ((F.map f₁.op.toLoc).toFunctor.obj x)).inv.1) ≫
      Pseudofunctor.CoGrothendieck.cartesianLift
        ((F.map f₁.op.toLoc).toFunctor.obj x) f₂ ≫
        Pseudofunctor.CoGrothendieck.cartesianLift x f₁
    simp only [Category.assoc]
  refine SliceExtension.ext_of_cart (f₂.left ≫ f₁.left) ψ ?_
  have hL : ((HodgeAtoms.Stack.isoP (F := F) (f₂ ≫ f₁) x).hom ≫
      (SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).hom).1 ≫ ψ =
      Pseudofunctor.CoGrothendieck.cartesianLift x (f₂ ≫ f₁) := by
    rw [hψ_eq1, ← Category.assoc]
    change (((HodgeAtoms.Stack.isoP (F := F) (f₂ ≫ f₁) x).hom ≫
        (SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).hom) ≫
        ((SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).inv ≫
        (HodgeAtoms.Stack.isoP (F := F) (f₂ ≫ f₁) x).inv)).1 ≫
          Pseudofunctor.CoGrothendieck.cartesianLift x (f₂ ≫ f₁) = _
    have hcancel : ((HodgeAtoms.Stack.isoP (F := F) (f₂ ≫ f₁) x).hom ≫
        (SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).hom) ≫
        ((SliceExtension.pullCompComponent (F := F) f₁.left f₂.left a0).inv ≫
        (HodgeAtoms.Stack.isoP (F := F) (f₂ ≫ f₁) x).inv) = 𝟙 _ := by
      rw [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    rw [hcancel]
    exact Category.id_comp _
  have hR : (((inclFibre (F := F) T₂ g₂).map
      ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x)) ≫
      (HodgeAtoms.Stack.isoP (F := F) f₂
        ((F.map f₁.op.toLoc).toFunctor.obj x)).hom ≫
      (SliceExtension.pull (F := F) f₂.left).map
        (HodgeAtoms.Stack.isoP (F := F) f₁ x).hom).1 ≫ ψ =
      Pseudofunctor.CoGrothendieck.cartesianLift x (f₂ ≫ f₁) := by
    rw [hψ_eq2, ← Category.assoc]
    change ((((inclFibre (F := F) T₂ g₂).map
        ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x)) ≫
        (HodgeAtoms.Stack.isoP (F := F) f₂
          ((F.map f₁.op.toLoc).toFunctor.obj x)).hom ≫
        (SliceExtension.pull (F := F) f₂.left).map
          (HodgeAtoms.Stack.isoP (F := F) f₁ x).hom) ≫
        ((SliceExtension.pull (F := F) f₂.left).map
          (HodgeAtoms.Stack.isoP (F := F) f₁ x).inv ≫
        (HodgeAtoms.Stack.isoP (F := F) f₂
          ((F.map f₁.op.toLoc).toFunctor.obj x)).inv)).1 ≫
        Pseudofunctor.CoGrothendieck.cartesianLift
          ((F.map f₁.op.toLoc).toFunctor.obj x) f₂ ≫
        Pseudofunctor.CoGrothendieck.cartesianLift x f₁ = _
    have hcancel : (((inclFibre (F := F) T₂ g₂).map
        ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x)) ≫
        (HodgeAtoms.Stack.isoP (F := F) f₂
          ((F.map f₁.op.toLoc).toFunctor.obj x)).hom ≫
        (SliceExtension.pull (F := F) f₂.left).map
          (HodgeAtoms.Stack.isoP (F := F) f₁ x).hom) ≫
        ((SliceExtension.pull (F := F) f₂.left).map
          (HodgeAtoms.Stack.isoP (F := F) f₁ x).inv ≫
        (HodgeAtoms.Stack.isoP (F := F) f₂
          ((F.map f₁.op.toLoc).toFunctor.obj x)).inv) =
        (inclFibre (F := F) T₂ g₂).map
          ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) :=
      cancel_mid_gen
        ((inclFibre (F := F) T₂ g₂).map
          ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x))
        (HodgeAtoms.Stack.isoP (F := F) f₂
          ((F.map f₁.op.toLoc).toFunctor.obj x))
        ((SliceExtension.pull (F := F) f₂.left).mapIso
          (HodgeAtoms.Stack.isoP (F := F) f₁ x))
    rw [hcancel]
    erw [cartesianLift_comp_cartesianLift (G := F) f₂ f₁ (f₂ ≫ f₁) rfl]
    have hι : ((inclFibre (F := F) T₂ g₂).map
        ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x)).1 =
        (Pseudofunctor.CoGrothendieck.ι F (Over.mk g₂)).map
          ((F.mapComp f₁.op.toLoc f₂.op.toLoc).hom.toNatTrans.app x) :=
      CategoryTheory.Functor.Fiber.inducedFunctor_comp_map
        (p := totalProj F) (S := T₂)
        (F := Pseudofunctor.CoGrothendieck.ι F (Over.mk g₂))
        (congrArg (fun G => G ⋙ Over.forget S)
          (Pseudofunctor.CoGrothendieck.comp_const F (Over.mk g₂))) _
    rw [hι]
    rw [ι_map_comp_cgHom]
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id, Pseudofunctor.mapComp'_eq_mapComp]
      exact Cat.Hom.hom_inv_id_toNatTrans_app (F.mapComp f₁.op.toLoc f₂.op.toLoc) x
  exact hL.trans hR.symm

end PullMk
end HodgeAtoms.Stack
