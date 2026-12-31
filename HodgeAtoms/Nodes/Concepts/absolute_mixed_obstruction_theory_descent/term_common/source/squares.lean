module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.DmSquare
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

/-- The two-cell comparison along an inverse cell is the inverse comparison. -/
theorem etaleTwo_symm_hom_app {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : StackInGroupoids.Hom Y X}
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Y.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) f g)
    (M : DifferentialStackModules X) :
    (etalePullbackTwoIso hX hY α.symm).hom.app M =
      (etalePullbackTwoIso hX hY α).inv.app M := by
  have h := congrArg (fun e => e.hom.app M) (etalePullbackTwoIso_trans hX hY α.symm α)
  rw [Iso.symm_self_id, dmModuleFaceEtaleTwoIsoRefl hX hY g] at h
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.refl_hom, NatTrans.id_app] at h
  have h2 := Iso.inv_hom_id_app (etalePullbackTwoIso hX hY α) M
  exact (cancel_mono ((etalePullbackTwoIso hX hY α).hom.app M)).mp (h.symm.trans h2.symm)

/-- Forward form of naturality of the composition isomorphism in the second map. -/
theorem comp_hom_whiskerLeft {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {f₁ f₂ : StackInGroupoids.Hom Y X}
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Y.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) f₁ f₂)
    (g : StackInGroupoids.Hom Z Y) (M : DifferentialStackModules X) :
    (dmModulePullbackComp g f₁ hZ hY hX).hom.app M ≫
        (etalePullbackTwoIso hX hZ
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α)).hom.app M =
      (dmModulePullback g hY hZ).map ((etalePullbackTwoIso hX hY α).hom.app M) ≫
        (dmModulePullbackComp g f₂ hZ hY hX).hom.app M := by
  have h := dmModulePullbackComp_inv_whiskerLeft hX hY hZ α g M
  have h' := congrArg (fun k => (dmModulePullbackComp g f₁ hZ hY hX).hom.app M ≫ k ≫
    (dmModulePullbackComp g f₂ hZ hY hX).hom.app M) h
  simp only [Category.assoc, Iso.hom_inv_id_app, Iso.inv_hom_id_app, Iso.hom_inv_id_app_assoc,
    Iso.inv_hom_id_app_assoc, Category.comp_id, Category.id_comp] at h'
  exact h'

/-- Forward form of naturality of the composition isomorphism in the first map. -/
theorem comp_hom_whiskerRight {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (f : StackInGroupoids.Hom Y X) {g₁ g₂ : StackInGroupoids.Hom Z Y}
    (β : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Z.toSchPseudofunctor)
      (G := Y.toSchPseudofunctor)) g₁ g₂)
    (M : DifferentialStackModules X) :
    (dmModulePullbackComp g₁ f hZ hY hX).hom.app M ≫
        (etalePullbackTwoIso hX hZ
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f)).hom.app M =
      (etalePullbackTwoIso hY hZ β).hom.app ((dmModulePullback f hX hY).obj M) ≫
        (dmModulePullbackComp g₂ f hZ hY hX).hom.app M := by
  have h := dmModulePullbackComp_inv_whiskerRight hX hY hZ f β M
  have h' := congrArg (fun k => (dmModulePullbackComp g₁ f hZ hY hX).hom.app M ≫ k ≫
    (dmModulePullbackComp g₂ f hZ hY hX).hom.app M) h
  simp only [Category.assoc, Iso.hom_inv_id_app, Iso.inv_hom_id_app, Iso.hom_inv_id_app_assoc,
    Iso.inv_hom_id_app_assoc, Category.comp_id, Category.id_comp] at h'
  exact h'

/-- Forward form of associativity of the composition isomorphisms. -/
theorem comp_hom_associator {W X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hW : IsDeligneMumford W) (t : StackInGroupoids.Hom Y X) (r : StackInGroupoids.Hom Z Y)
    (q : StackInGroupoids.Hom W Z) (M : DifferentialStackModules X) :
    (dmModulePullbackComp q r hW hZ hY).hom.app ((dmModulePullback t hX hY).obj M) ≫
        (dmModulePullbackComp (q.vcomp r) t hW hY hX).hom.app M =
      (dmModulePullback q hZ hW).map ((dmModulePullbackComp r t hZ hY hX).hom.app M) ≫
        (dmModulePullbackComp q (r.vcomp t) hW hZ hX).hom.app M ≫
          (etalePullbackTwoIso hX hW (Pseudofunctor.StrongTrans.associator q r t)).inv.app M := by
  have h := dmModulePullbackComp_inv_associator hX hY hZ hW t r q M
  apply (cancel_mono ((dmModulePullbackComp (q.vcomp r) t hW hY hX).inv.app M ≫
    (dmModulePullbackComp q r hW hZ hY).inv.app ((dmModulePullback t hX hY).obj M))).mp
  simp only [Category.assoc, Iso.hom_inv_id_app, Iso.inv_hom_id_app, Iso.hom_inv_id_app_assoc,
    Iso.inv_hom_id_app_assoc, Category.comp_id, Category.id_comp]
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id, ← Functor.map_comp,
    CategoryTheory.Functor.map_id]

/-- Pulling a map back in two steps is pulling back along the composite, through the
composition isomorphism. -/
theorem comp_map_eq {T W X : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom T W) (r : StackInGroupoids.Hom W X)
    (hT : IsDeligneMumford T) (hW : IsDeligneMumford W) (hX : IsDeligneMumford X)
    {A B : DifferentialStackModules X} (k : A ⟶ B) :
    (dmModulePullback t hW hT).map ((dmModulePullback r hX hW).map k) =
      (dmModulePullbackComp t r hT hW hX).hom.app A ≫
        (dmModulePullback (t.vcomp r) hX hT).map k ≫
          (dmModulePullbackComp t r hT hW hX).inv.app B := by
  have h := (dmModulePullbackComp t r hT hW hX).hom.naturality k
  simp only [Functor.comp_map] at h
  calc (dmModulePullback t hW hT).map ((dmModulePullback r hX hW).map k)
      = ((dmModulePullback t hW hT).map ((dmModulePullback r hX hW).map k) ≫
          (dmModulePullbackComp t r hT hW hX).hom.app B) ≫
          (dmModulePullbackComp t r hT hW hX).inv.app B := by
        simp only [Category.assoc, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id]
    _ = (dmModulePullbackComp t r hT hW hX).hom.app A ≫
          (dmModulePullback (t.vcomp r) hX hT).map k ≫
            (dmModulePullbackComp t r hT hW hX).inv.app B := by
        rw [h]; simp only [Category.assoc]

/-- The square comparison of a composite cell is the composite of the square
comparisons. -/
theorem sq_trans_app {W U V V' X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom U X) (a : StackInGroupoids.Hom W U)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (a.vcomp q) (b.vcomp p))
    (r : StackInGroupoids.Hom V' X) (e : StackInGroupoids.Hom W V')
    (c₂ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (b.vcomp p) (e.vcomp r))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U) (hV : IsDeligneMumford V)
    (hV' : IsDeligneMumford V') (hW : IsDeligneMumford W)
    (M : DifferentialStackModules X) :
    (dmModuleSquareOfCell q a p b c hX hU hV hW).hom.app M ≫
        (dmModuleSquareOfCell p b r e c₂ hX hV hV' hW).hom.app M =
      (dmModuleSquareOfCell q a r e (c ≪≫ c₂) hX hU hV' hW).hom.app M := by
  rw [dmModuleSquareOfCell_hom_app, dmModuleSquareOfCell_hom_app,
    dmModuleSquareOfCell_hom_app, etalePullbackTwoIso_trans hX hW c c₂]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc,
    Category.comp_id, Category.assoc]

/-- The square comparison of a cell whiskered on the right by one map, with the
same outer map on both sides, is the two-cell comparison of the original cell
at the pulled-back module. -/
theorem sq_whiskerRight_app {W U X : StackInGroupoids.{u}}
    (r : StackInGroupoids.Hom U X) {A B : StackInGroupoids.Hom W U}
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.toSchPseudofunctor)
      (G := U.toSchPseudofunctor)) A B)
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U) (hW : IsDeligneMumford W)
    (M : DifferentialStackModules X) :
    (dmModuleSquareOfCell r A r B
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c r)
      hX hU hU hW).hom.app M =
      (etalePullbackTwoIso hU hW c).hom.app ((dmModulePullback r hX hU).obj M) := by
  have hwr := comp_hom_whiskerRight hX hU hW r c M
  rw [dmModuleSquareOfCell_hom_app, reassoc_of% hwr]
  simp only [Category.assoc, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id]

/-- The square comparison of a cell whiskered on the left by one map is the
pullback of the square comparison of the original cell, through the composition
isomorphisms. -/
theorem sq_whiskerLeft_app {T W U V X : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom T W) (q : StackInGroupoids.Hom U X)
    (a : StackInGroupoids.Hom W U) (p : StackInGroupoids.Hom V X)
    (b : StackInGroupoids.Hom W V)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (a.vcomp q) (b.vcomp p))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U) (hV : IsDeligneMumford V)
    (hW : IsDeligneMumford W) (hT : IsDeligneMumford T)
    (M : DifferentialStackModules X) :
    (dmModuleSquareOfCell q (t.vcomp a) p (t.vcomp b)
      (Pseudofunctor.StrongTrans.associator t a q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t c ≪≫
        (Pseudofunctor.StrongTrans.associator t b p).symm)
      hX hU hV hT).hom.app M =
      (dmModulePullbackComp t a hT hW hU).inv.app ((dmModulePullback q hX hU).obj M) ≫
        (dmModulePullback t hW hT).map
          ((dmModuleSquareOfCell q a p b c hX hU hV hW).hom.app M) ≫
        (dmModulePullbackComp t b hT hW hV).hom.app ((dmModulePullback p hX hV).obj M) := by
  have key1 : (dmModulePullbackComp (t.vcomp a) q hT hU hX).hom.app M ≫
        (etalePullbackTwoIso hX hT (Pseudofunctor.StrongTrans.associator t a q)).hom.app M =
      (dmModulePullbackComp t a hT hW hU).inv.app ((dmModulePullback q hX hU).obj M) ≫
        (dmModulePullback t hW hT).map ((dmModulePullbackComp a q hW hU hX).hom.app M) ≫
        (dmModulePullbackComp t (a.vcomp q) hT hW hX).hom.app M := by
    have hassoc := comp_hom_associator hX hU hW hT q a t M
    apply (cancel_epi ((dmModulePullbackComp t a hT hW hU).hom.app
      ((dmModulePullback q hX hU).obj M))).mp
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc,
      Category.comp_id, Category.id_comp]
    rw [reassoc_of% hassoc]
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj]
    exact Category.comp_id ((dmModulePullback t hW hT).map
      ((dmModulePullbackComp a q hW hU hX).hom.app M) ≫
      (dmModulePullbackComp t (a.vcomp q) hT hW hX).hom.app M)
  have key3 : (dmModulePullbackComp t (b.vcomp p) hT hW hX).hom.app M ≫
        (etalePullbackTwoIso hX hT (Pseudofunctor.StrongTrans.associator t b p)).inv.app M ≫
        (dmModulePullbackComp (t.vcomp b) p hT hV hX).inv.app M =
      (dmModulePullback t hW hT).map ((dmModulePullbackComp b p hW hV hX).inv.app M) ≫
        (dmModulePullbackComp t b hT hW hV).hom.app ((dmModulePullback p hX hV).obj M) := by
    have hassocb := comp_hom_associator hX hV hW hT p b t M
    have hassocb' := hassocb.symm
    apply (cancel_epi ((dmModulePullback t hW hT).map
      ((dmModulePullbackComp b p hW hV hX).hom.app M))).mp
    calc (dmModulePullback t hW hT).map ((dmModulePullbackComp b p hW hV hX).hom.app M) ≫
            ((dmModulePullbackComp t (b.vcomp p) hT hW hX).hom.app M ≫
              (etalePullbackTwoIso hX hT (Pseudofunctor.StrongTrans.associator t b p)).inv.app M ≫
              (dmModulePullbackComp (t.vcomp b) p hT hV hX).inv.app M)
        = (dmModulePullbackComp t b hT hW hV).hom.app ((dmModulePullback p hX hV).obj M) ≫
            (dmModulePullbackComp (t.vcomp b) p hT hV hX).hom.app M ≫
            (dmModulePullbackComp (t.vcomp b) p hT hV hX).inv.app M := by
          rw [reassoc_of% hassocb']
      _ = (dmModulePullbackComp t b hT hW hV).hom.app ((dmModulePullback p hX hV).obj M) := by
          rw [Iso.hom_inv_id_app]
          exact Category.comp_id _
      _ = (dmModulePullback t hW hT).map ((dmModulePullbackComp b p hW hV hX).hom.app M) ≫
            ((dmModulePullback t hW hT).map ((dmModulePullbackComp b p hW hV hX).inv.app M) ≫
              (dmModulePullbackComp t b hT hW hV).hom.app ((dmModulePullback p hX hV).obj M)) := by
          rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
            CategoryTheory.Functor.map_id, Category.id_comp]
  have hwl := comp_hom_whiskerLeft hX hW hT c t M
  rw [dmModuleSquareOfCell_hom_app, dmModuleSquareOfCell_hom_app,
    etalePullbackTwoIso_trans hX hT _ _, etalePullbackTwoIso_trans hX hT _ _]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [etaleTwo_symm_hom_app hX hT _ M, reassoc_of% key1, reassoc_of% hwl, key3]

/-- The component of a composite cell is the composite of the components. -/
theorem cellAt_trans_hom {X Y : SchPseudofunctor.{u}} {a b c : X ⟶ Y}
    (α : a ≅ b) (β : b ≅ c) (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : X.obj V) :
    cellAt (α ≪≫ β).hom V y = cellAt α.hom V y ≫ cellAt β.hom V y := rfl

/-- The component of a left-whiskered cell is the component at the image point. -/
theorem cellAt_whiskerLeftIso_hom {X Y Z : SchPseudofunctor.{u}}
    (d : X ⟶ Y) {f g : Y ⟶ Z} (σ : f ≅ g) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (w : X.obj V) :
    cellAt (Bicategory.whiskerLeftIso d σ).hom V w =
      cellAt σ.hom V ((d.app V).toFunctor.obj w) := by
  rw [Bicategory.whiskerLeftIso_hom]
  change ((Bicategory.whiskerLeft d σ.hom).as.app V).toNatTrans.app w = _
  rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
  exact Cat.whiskerLeft_app (d.app V) (σ.hom.as.app V) w

/-- The component of a right-whiskered cell is the image of the component. -/
theorem cellAt_whiskerRightIso_hom {X Y Z : SchPseudofunctor.{u}}
    {f g : X ⟶ Y} (σ : f ≅ g) (k : Y ⟶ Z) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (w : X.obj V) :
    cellAt (Bicategory.whiskerRightIso σ k).hom V w =
      (k.app V).toFunctor.map (cellAt σ.hom V w) := rfl

/-- The component of an associator cell is the identity. -/
theorem cellAt_associator_hom {W X Y Z : SchPseudofunctor.{u}}
    (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (w : W.obj V) :
    cellAt (Pseudofunctor.StrongTrans.associator a b c).hom V w = 𝟙 _ := rfl

/-- The component of an inverse associator cell is the identity. -/
theorem cellAt_associator_inv {W X Y Z : SchPseudofunctor.{u}}
    (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (w : W.obj V) :
    cellAt (Pseudofunctor.StrongTrans.associator a b c).inv V w = 𝟙 _ := rfl

/-- Two cells of stack maps that agree at every test object and point are equal. -/
theorem iso_eq_of_cellAt_eq {X Y : SchPseudofunctor.{u}} {a b : X ⟶ Y}
    {α β : a ≅ b} (h : ∀ V y, cellAt α.hom V y = cellAt β.hom V y) : α = β := by
  apply Iso.ext
  ext V y
  exact h V y

end HodgeAtoms.DmSquare
