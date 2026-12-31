module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false

private theorem dmModulePullbackCongr_hom_app_gen
    {Y Z : StackInGroupoids.{u}} {g g' : StackInGroupoids.Hom Y Z}
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) (h : g = g')
    {hCZ hCZ_M : (etaleTopology Z.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    {hCY : (etaleTopology Y.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    (M : SheafOfModules.{u + 1}
      (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ_M)) :
    @NatTrans.app
      (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ))
      _
      (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY))
      _
      (dmModulePullback g hZ hY) (dmModulePullback g' hZ hY)
      (@Iso.hom
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ) ⥤
         SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY))
        _
        (dmModulePullback g hZ hY) (dmModulePullback g' hZ hY)
        (dmModulePullbackCongr hZ hY h))
      M =
      @eqToHom
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY))
        _ _ _
        (congrArg (fun k => (dmModulePullback k hZ hY).obj M) h) := by
  subst h
  rw [dmModulePullbackCongr_def]
  simp

private theorem eq_elim_all_v2 {C : Type*} {inst : CategoryStruct C} {W X Y Z : C}
    {b b' : W ⟶ X} {d d' : X ⟶ Y} {r r' : Y ⟶ Z} {l l' : W ⟶ Z}
    (h : @CategoryStruct.comp C inst W X Z b (@CategoryStruct.comp C inst X Y Z d r) = l)
    (hl : l = l') (hb : b = b') (hd : d = d') (hr : r = r') :
    l' = @CategoryStruct.comp C inst W X Z b' (@CategoryStruct.comp C inst X Y Z d' r') := by
  rw [← hl, ← hb, ← hd, ← hr]
  exact h.symm

private theorem comp4_eq_of_last {C : Type*} {inst : CategoryStruct C} {A B D E F : C}
    {f₁ : A ⟶ B} {f₂ : B ⟶ D} {f₃ : D ⟶ E} {f₄ f₄' : E ⟶ F} {lhs : A ⟶ F}
    (hlhs : @CategoryStruct.comp C inst _ _ _ f₁
      (@CategoryStruct.comp C inst _ _ _ f₂
        (@CategoryStruct.comp C inst _ _ _ f₃ f₄)) = lhs)
    (h4 : f₄ = f₄') :
    lhs = @CategoryStruct.comp C inst _ _ _ f₁
      (@CategoryStruct.comp C inst _ _ _ f₂
        (@CategoryStruct.comp C inst _ _ _ f₃ f₄')) := by
  rw [← hlhs, h4]

private theorem comp4_eq_of_first {C : Type*} {inst : CategoryStruct C} {A B D E F : C}
    {f₁ f₁' : A ⟶ B} {f₂ : B ⟶ D} {f₃ : D ⟶ E} {f₄ : E ⟶ F} {lhs : A ⟶ F}
    (hlhs : @CategoryStruct.comp C inst _ _ _ f₁
      (@CategoryStruct.comp C inst _ _ _ f₂
        (@CategoryStruct.comp C inst _ _ _ f₃ f₄)) = lhs)
    (h1 : f₁ = f₁') :
    lhs = @CategoryStruct.comp C inst _ _ _ f₁'
      (@CategoryStruct.comp C inst _ _ _ f₂
        (@CategoryStruct.comp C inst _ _ _ f₃ f₄)) := by
  rw [← hlhs, h1]

private theorem comp3_eq_id {C : Type*} {inst : CategoryStruct C} {A B D E : C}
    {f₁ : A ⟶ B} {f₂ : B ⟶ D} {f₃ : D ⟶ E} {lhs : A ⟶ E}
    (hlhs : @CategoryStruct.comp C inst _ _ _ f₁
      (@CategoryStruct.comp C inst _ _ _ f₂ f₃) = lhs) :
    lhs = @CategoryStruct.comp C inst _ _ _ f₁
      (@CategoryStruct.comp C inst _ _ _ f₂ f₃) :=
  hlhs.symm

private theorem transport_eq_across_subsingleton
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u + 1}}
    {hC₁ hC₂ : J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})}
    {A₁ B₁ : SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ R hC₁)}
    {A₂ B₂ : SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ R hC₂)}
    {f₁ g₁ : A₁ ⟶ B₁} {f₂ g₂ : A₂ ⟶ B₂}
    (hA : HEq A₁ A₂) (hB : HEq B₁ B₂)
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (h : f₁ = g₁) : f₂ = g₂ := by
  cases Subsingleton.elim hC₁ hC₂
  cases eq_of_heq hA
  cases eq_of_heq hB
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact h

private theorem comp_heq
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u + 1}}
    {hC₁ hC₂ : J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})}
    {A₁ B₁ D₁ : SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ R hC₁)}
    {A₂ B₂ D₂ : SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ R hC₂)}
    {f₁ : A₁ ⟶ B₁} {g₁ : B₁ ⟶ D₁}
    {f₂ : A₂ ⟶ B₂} {g₂ : B₂ ⟶ D₂}
    (hA : HEq A₁ A₂) (hB : HEq B₁ B₂) (hD : HEq D₁ D₂)
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (@CategoryStruct.comp _ (@SheafOfModules.instCategory _ _ _ (@ringCatSheaf _ _ _ R hC₁)).toCategoryStruct _ _ _ f₁ g₁)
        (@CategoryStruct.comp _ (@SheafOfModules.instCategory _ _ _ (@ringCatSheaf _ _ _ R hC₂)).toCategoryStruct _ _ _ f₂ g₂) := by
  cases Subsingleton.elim hC₁ hC₂
  cases eq_of_heq hA
  cases eq_of_heq hB
  cases eq_of_heq hD
  cases eq_of_heq hf
  cases eq_of_heq hg
  rfl

private theorem eqToHom_heq
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u + 1}}
    {hC₁ hC₂ : J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})}
    {A₁ B₁ : SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ R hC₁)}
    {A₂ B₂ : SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ R hC₂)}
    (hA : HEq A₁ A₂) (hB : HEq B₁ B₂)
    (h₁ : A₁ = B₁) (h₂ : A₂ = B₂) :
    HEq (@eqToHom (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ R hC₁)) _ A₁ B₁ h₁)
        (@eqToHom (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ R hC₂)) _ A₂ B₂ h₂) := by
  cases Subsingleton.elim hC₁ hC₂
  cases eq_of_heq hA
  cases eq_of_heq hB
  rfl

private theorem obj_heq
    {Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    {hCZ₁ hCZ₂ hCZ_M : (etaleTopology Z.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    {hCY₁ hCY₂ : (etaleTopology Y.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    (M : SheafOfModules.{u + 1}
      (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ_M)) :
    HEq (@Functor.obj
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ₁)) _
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₁)) _
        (dmModulePullback f hZ hY) M)
      (@Functor.obj
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ₂)) _
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₂)) _
        (dmModulePullback f hZ hY) M) := by
  cases Subsingleton.elim hCZ₁ hCZ₂
  cases Subsingleton.elim hCY₁ hCY₂
  rfl

private theorem obj_comp_heq
    {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    {hCW₁ hCW₂ hCW_M : (etaleTopology W.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    {hCZ₁ hCZ₂ : (etaleTopology Z.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    {hCY₁ hCY₂ : (etaleTopology Y.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    (M : SheafOfModules.{u + 1}
      (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW_M)) :
    HEq (@Functor.obj
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ₁)) _
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₁)) _
        (dmModulePullback f hZ hY)
        (@Functor.obj
          (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW₁)) _
          (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ₁)) _
          (dmModulePullback g hW hZ) M))
      (@Functor.obj
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ₂)) _
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₂)) _
        (dmModulePullback f hZ hY)
        (@Functor.obj
          (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW₂)) _
          (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ₂)) _
          (dmModulePullback g hW hZ) M)) := by
  cases Subsingleton.elim hCW₁ hCW₂
  cases Subsingleton.elim hCZ₁ hCZ₂
  cases Subsingleton.elim hCY₁ hCY₂
  rfl

private theorem comp_inv_app_heq
    {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    {hCW₁ hCW₂ hCW_M : (etaleTopology W.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    {hCY₁ hCY₂ : (etaleTopology Y.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    (M : SheafOfModules.{u + 1}
      (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW_M)) :
    HEq (@NatTrans.app
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW₁)) _
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₁)) _
        _ _
        (@Iso.inv
          (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW₁) ⥤
           SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₁)) _
          _ _ (dmModulePullbackComp f g hY hZ hW)) M)
      (@NatTrans.app
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW₂)) _
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₂)) _
        _ _
        (@Iso.inv
          (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW₂) ⥤
           SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₂)) _
          _ _ (dmModulePullbackComp f g hY hZ hW)) M) := by
  cases Subsingleton.elim hCW₁ hCW₂
  cases Subsingleton.elim hCY₁ hCY₂
  rfl

private theorem comp_hom_app_heq
    {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    {hCW₁ hCW₂ hCW_M : (etaleTopology W.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    {hCY₁ hCY₂ : (etaleTopology Y.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    (M : SheafOfModules.{u + 1}
      (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW_M)) :
    HEq (@NatTrans.app
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW₁)) _
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₁)) _
        _ _
        (@Iso.hom
          (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW₁) ⥤
           SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₁)) _
          _ _ (dmModulePullbackComp f g hY hZ hW)) M)
      (@NatTrans.app
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW₂)) _
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₂)) _
        _ _
        (@Iso.hom
          (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing W.toSchPseudofunctor) hCW₂) ⥤
           SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₂)) _
          _ _ (dmModulePullbackComp f g hY hZ hW)) M) := by
  cases Subsingleton.elim hCW₁ hCW₂
  cases Subsingleton.elim hCY₁ hCY₂
  rfl

private theorem map_isoInv_heq
    {Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    {hCZ₁ hCZ₂ hCZ₃ hCZ₄ hCZ_A : (etaleTopology Z.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    {hCY₁ hCY₂ : (etaleTopology Y.toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u + 1})}
    {A B : SheafOfModules.{u + 1}
      (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ_A)}
    (e : A ≅ B) :
    HEq (@CategoryTheory.Functor.map
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ₁)) _
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₁)) _
        (dmModulePullback f hZ hY) _ _
        (@Iso.inv (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ₃)) _ _ _ e))
      (@CategoryTheory.Functor.map
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ₂)) _
        (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY₂)) _
        (dmModulePullback f hZ hY) _ _
        (@Iso.inv (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ₄)) _ _ _ e)) := by
  cases Subsingleton.elim hCZ₁ hCZ₂
  cases Subsingleton.elim hCZ₃ hCZ₁
  cases Subsingleton.elim hCZ₄ hCZ₁
  cases Subsingleton.elim hCY₁ hCY₂
  rfl

/-- Expanded form of `twoTermCocycleLaw` with every congruence component rewritten to `eqToHom`. -/
theorem twoTermCocycleLaw_expanded
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M)
    (hcocycle : twoTermCocycleLaw S G hX action hProd hTriple lin) :
    (dmModulePullbackComp action.mulWhisker action.smul hTriple hProd hX).inv.app M ≫
      (dmModulePullback action.mulWhisker hProd hTriple).map lin.inv ≫
      (dmModulePullbackComp action.mulWhisker
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hTriple hProd hX).hom.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hTriple).obj M)
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm)) =
    (eqToHom (congrArg (fun k => (dmModulePullback k hX hTriple).obj M) action.mul_smul) ≫
        (dmModulePullbackComp (Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker)
          action.smul hTriple hProd hX).inv.app M ≫
        (dmModulePullback (Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker)
          hProd hTriple).map lin.inv ≫
        (dmModulePullbackComp (Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker)
          (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
          hTriple hProd hX).hom.app M) ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hTriple).obj M)
        (equivariantLinearization_hbq S G action)) ≫
      ((dmModulePullbackComp action.faceDrop action.smul hTriple hProd hX).inv.app M ≫
        (dmModulePullback action.faceDrop hProd hTriple).map lin.inv ≫
        (dmModulePullbackComp action.faceDrop
          (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
          hTriple hProd hX).hom.app M) := by
  unfold twoTermCocycleLaw at hcocycle
  have hlhs := Eq.refl (twoTermCocycleLeft S G hX action hProd hTriple lin)
  conv at hlhs => lhs; unfold twoTermCocycleLeft
  have hl := comp4_eq_of_last hlhs (dmModulePullbackCongr_hom_app_gen hX hTriple _ M)
  have hbhs := Eq.refl (twoTermCocycleToBq S G hX action hProd hTriple lin)
  conv at hbhs => lhs; unfold twoTermCocycleToBq
  have hb := comp4_eq_of_first hbhs (dmModulePullbackCongr_hom_app_gen hX hTriple _ M)
  have hrhs := Eq.refl (twoTermCocycleFromRa S G hX action hProd hTriple lin)
  conv at hrhs => lhs; unfold twoTermCocycleFromRa
  have hr := comp3_eq_id hrhs
  have h1 := eq_elim_all_v2 hcocycle.symm hl hb
    (dmModulePullbackCongr_hom_app_gen hX hTriple _ M) hr
  refine transport_eq_across_subsingleton
    (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M) ?_ ?_ h1
  · exact comp_heq (obj_heq _ hX hTriple M) (obj_comp_heq _ _ hX hProd hTriple M) (obj_heq _ hX hTriple M)
      (comp_inv_app_heq _ _ hTriple hProd hX M)
      (comp_heq (obj_comp_heq _ _ hX hProd hTriple M) (obj_comp_heq _ _ hX hProd hTriple M) (obj_heq _ hX hTriple M)
        (map_isoInv_heq _ hProd hTriple lin)
        (comp_heq (obj_comp_heq _ _ hX hProd hTriple M) (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M)
          (comp_hom_app_heq _ _ hTriple hProd hX M)
          (eqToHom_heq (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M) _ _)))
  · exact comp_heq (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M)
      (comp_heq (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M)
        (eqToHom_heq (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M) _ _)
        (comp_heq (obj_heq _ hX hTriple M) (obj_comp_heq _ _ hX hProd hTriple M) (obj_heq _ hX hTriple M)
          (comp_inv_app_heq _ _ hTriple hProd hX M)
          (comp_heq (obj_comp_heq _ _ hX hProd hTriple M) (obj_comp_heq _ _ hX hProd hTriple M) (obj_heq _ hX hTriple M)
            (map_isoInv_heq _ hProd hTriple lin)
            (comp_hom_app_heq _ _ hTriple hProd hX M))))
      (comp_heq (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M)
        (eqToHom_heq (obj_heq _ hX hTriple M) (obj_heq _ hX hTriple M) _ _)
        (comp_heq (obj_heq _ hX hTriple M) (obj_comp_heq _ _ hX hProd hTriple M) (obj_heq _ hX hTriple M)
          (comp_inv_app_heq _ _ hTriple hProd hX M)
          (comp_heq (obj_comp_heq _ _ hX hProd hTriple M) (obj_comp_heq _ _ hX hProd hTriple M) (obj_heq _ hX hTriple M)
            (map_isoInv_heq _ hProd hTriple lin)
            (comp_hom_app_heq _ _ hTriple hProd hX M))))

/-- The cocycle law holds for any comparison isomorphism between pullbacks of a
zero sheaf of modules: the source of either side of `twoTermCocycleLaw` is the
triple action-domain pullback of the zero sheaf, which is again zero (module
pullback is additive, hence preserves zero morphisms), and every morphism out
of a zero object equals every other such morphism. -/
theorem twoTermCocycleLaw_of_isZero
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hM : CategoryTheory.Limits.IsZero M)
    (lin : (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M) :
    twoTermCocycleLaw S G hX action hProd hTriple lin := by
  unfold twoTermCocycleLaw
  letI : (dmModulePullback (Pseudofunctor.StrongTrans.vcomp action.mulWhisker action.smul)
      hX hTriple).Additive := by
    unfold dmModulePullback
    exact (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (tripDom (S := S) (G := G) toBase).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism _ hX hTriple)).choose
  letI : (dmModulePullback (Pseudofunctor.StrongTrans.vcomp action.mulWhisker action.smul)
      hX hTriple).PreservesZeroMorphisms := inferInstance
  exact (Functor.map_isZero _ hM).eq_of_src _ _

end HodgeAtoms
