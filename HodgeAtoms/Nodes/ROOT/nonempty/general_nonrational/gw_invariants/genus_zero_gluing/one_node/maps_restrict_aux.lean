module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q

/-- **Transport of the point along a pulled-back family.** The point of the family of `m` at a
pulled-back object, followed by the map of curves of the defining commutation cell, is the point
of the pulled-back object followed by the map of curves of the commutation isomorphism of the
second family. -/
theorem CurveStackModel.point_pulledFamilyMap_hom {n : ℕ} {B C M M' B'' : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (p : StackInGroupoids.Hom M B) (p' : StackInGroupoids.Hom M' B'')
    (g : StackInGroupoids.Hom M' M) (b : StackInGroupoids.Hom B'' B)
    (c : Cell(M', B; g.vcomp p, p'.vcomp b)) (S : Scheme.{0})
    (w' : (twoFibreProductStack p' (pulledCurves b q)).toSchPseudofunctor.obj ⟨op S⟩) :
    (m.point p S (((pulledFamilyMap p q p' g b c).app ⟨op S⟩).toFunctor.obj w')).hom ≫
        (m.familyMap
          (((c.hom.as.app ⟨op S⟩).toNatTrans.app (fib[fst(p',pulledCurves b q),⟨op S⟩].obj w')) ≫
            fib[b,⟨op S⟩].map (((twoFibreProductComm p' (pulledCurves b q)).hom.as.app ⟨op S⟩).toNatTrans.app w') ≫
            ((twoFibreProductComm b q).hom.as.app ⟨op S⟩).toNatTrans.app (fib[snd(p',pulledCurves b q),⟨op S⟩].obj w'))).hom =
      (m.point b S (((snd(p',pulledCurves b q)).app ⟨op S⟩).toFunctor.obj w')).hom ≫
        (m.familyMap (((twoFibreProductComm b q).hom.as.app ⟨op S⟩).toNatTrans.app
          (((snd(p',pulledCurves b q)).app ⟨op S⟩).toFunctor.obj w'))).hom := by
  have hfamcomp : ∀ {T : Scheme.{0}} {x y z : B.toSchPseudofunctor.obj ⟨op T⟩} (u : x ⟶ y) (v : y ⟶ z),
      (m.familyMap (u ≫ v)).hom = (m.familyMap u).hom ≫ (m.familyMap v).hom := by
    intro T x y z u v
    show (familyHom ((fib[m.b,⟨op T⟩].map (u ≫ v)))).left.hom = _
    rw [Functor.map_comp]
    exact HodgeAtoms.Stack.familyHom_comp_left_hom _ _
  have hfamid : ∀ {T : Scheme.{0}} {x : B.toSchPseudofunctor.obj ⟨op T⟩},
      (m.familyMap (𝟙 x)).hom = 𝟙 _ := by
    intro T x
    show (familyHom ((fib[m.b,⟨op T⟩].map (𝟙 x)))).left.hom = _
    rw [CategoryTheory.Functor.map_id]
    exact congrArg (fun F => F.left.hom) (HodgeAtoms.familyHom_id (fib[m.b,⟨op T⟩].obj x))
  have hhom : ∀ {U V W : AlgSpace.{0}} (f1 : U ⟶ V) (g1 : V ⟶ W), (f1 ≫ g1).hom = f1.hom ≫ g1.hom :=
    fun f1 g1 => rfl
  have hθ : ((((Bicategory.associator (B := SchPseudofunctor.{0}) _ g p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ p' b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm p' (pulledCurves b q)) b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (twoFibreProductComm b q) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ q).symm)).hom.as.app ⟨op S⟩).toNatTrans.app w') =
      ((c.hom.as.app ⟨op S⟩).toNatTrans.app (fib[fst(p',pulledCurves b q),⟨op S⟩].obj w')) ≫
        fib[b,⟨op S⟩].map (((twoFibreProductComm p' (pulledCurves b q)).hom.as.app ⟨op S⟩).toNatTrans.app w') ≫
        ((twoFibreProductComm b q).hom.as.app ⟨op S⟩).toNatTrans.app (fib[snd(p',pulledCurves b q),⟨op S⟩].obj w') := by
    have L1 : ∀ {A B' : SchPseudofunctor.{0}} {f1 g1 h1 : A ⟶ B'} (α : f1 ⟶ g1) (β : g1 ⟶ h1)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : A.obj V),
        (((α ≫ β).as.app V).toNatTrans.app w) =
          ((α.as.app V).toNatTrans.app w) ≫ ((β.as.app V).toNatTrans.app w) := by
      intro A B' f1 g1 h1 α β V w; rfl
    have LWLI : ∀ {A B' C : SchPseudofunctor.{0}} (f : A ⟶ B') {g1 h1 : B' ⟶ C} (e : g1 ≅ h1)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : A.obj V),
        (((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f e).hom.as.app V).toNatTrans.app w) =
          ((e.hom.as.app V).toNatTrans.app ((f.app V).toFunctor.obj w)) := by
      intro A B' C f g1 h1 e V w; rfl
    have LWRI : ∀ {A B' C : SchPseudofunctor.{0}} {f1 g1 : A ⟶ B'} (e : f1 ≅ g1) (h : B' ⟶ C)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : A.obj V),
        (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e h).hom.as.app V).toNatTrans.app w) =
          ((h.app V).toFunctor.map ((e.hom.as.app V).toNatTrans.app w)) := by
      intro A B' C f1 g1 e h V w; rfl
    have LAA : ∀ {A B' C D : SchPseudofunctor.{0}} (f : A ⟶ B') (g1 : B' ⟶ C) (h1 : C ⟶ D)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : A.obj V),
        (((Bicategory.associator (B := SchPseudofunctor.{0}) f g1 h1).hom.as.app V).toNatTrans.app w) = 𝟙 _ := by
      intro A B' C D f g1 h1 V w; rfl
    have LAAS : ∀ {A B' C D : SchPseudofunctor.{0}} (f : A ⟶ B') (g1 : B' ⟶ C) (h1 : C ⟶ D)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : A.obj V),
        ((((Bicategory.associator (B := SchPseudofunctor.{0}) f g1 h1).symm.hom).as.app V).toNatTrans.app w) = 𝟙 _ := by
      intro A B' C D f g1 h1 V w; rfl
    simp only [Iso.trans_hom, L1, LWLI, LWRI, LAA, LAAS, Category.id_comp, Category.comp_id]
    erw [Category.id_comp]
  have hcomm : ((((Bicategory.associator (B := SchPseudofunctor.{0}) _ g p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ p' b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm p' (pulledCurves b q)) b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (twoFibreProductComm b q) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ q).symm)).hom.as.app ⟨op S⟩).toNatTrans.app w') =
      ((twoFibreProductComm p q).hom.as.app ⟨op S⟩).toNatTrans.app
        (((pulledFamilyMap p q p' g b c).app ⟨op S⟩).toFunctor.obj w') := by
    have L1 : ∀ {A B' : SchPseudofunctor.{0}} {f1 g1 h1 : A ⟶ B'} (α : f1 ⟶ g1) (β : g1 ⟶ h1)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : A.obj V),
        (((α ≫ β).as.app V).toNatTrans.app w) =
          ((α.as.app V).toNatTrans.app w) ≫ ((β.as.app V).toNatTrans.app w) := by
      intro A B' f1 g1 h1 α β V w; rfl
    have LWL : ∀ {A B' C : SchPseudofunctor.{0}} (f : A ⟶ B') {g1 h1 : B' ⟶ C} (α : g1 ⟶ h1)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : A.obj V),
        (((f ◁ α).as.app V).toNatTrans.app w) =
          ((α.as.app V).toNatTrans.app ((f.app V).toFunctor.obj w)) := by
      intro A B' C f g1 h1 α V w; rfl
    have LWR : ∀ {A B' C : SchPseudofunctor.{0}} {f1 g1 : A ⟶ B'} (α : f1 ⟶ g1) (h : B' ⟶ C)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : A.obj V),
        (((α ▷ h).as.app V).toNatTrans.app w) =
          ((h.app V).toFunctor.map ((α.as.app V).toNatTrans.app w)) := by
      intro A B' C f1 g1 α h V w; rfl
    have LAA : ∀ {A B' C D : SchPseudofunctor.{0}} (f : A ⟶ B') (g1 : B' ⟶ C) (h1 : C ⟶ D)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : A.obj V),
        (((Bicategory.associator (B := SchPseudofunctor.{0}) f g1 h1).hom.as.app V).toNatTrans.app w) = 𝟙 _ := by
      intro A B' C D f g1 h1 V w; rfl
    have LAAI : ∀ {A B' C D : SchPseudofunctor.{0}} (f : A ⟶ B') (g1 : B' ⟶ C) (h1 : C ⟶ D)
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : A.obj V),
        (((Bicategory.associator (B := SchPseudofunctor.{0}) f g1 h1).inv.as.app V).toNatTrans.app w) = 𝟙 _ := by
      intro A B' C D f g1 h1 V w; rfl
    have h := congrArg (fun α => (α.as.app ⟨op S⟩).toNatTrans.app w')
      (twoFibreProductLift_comm p q (fst(p',pulledCurves b q) ≫ g) (snd(p',pulledCurves b q) ≫ snd(b,q)) (Bicategory.associator (B := SchPseudofunctor.{0}) _ g p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ p' b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm p' (pulledCurves b q)) b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (twoFibreProductComm b q) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ q).symm))
    simp only [L1, LWL, LWR, LAA, LAAI, twoFibreProductLift_fstIso_hom_app,
      twoFibreProductLift_sndIso_hom_app, CategoryTheory.Functor.map_id, Category.id_comp] at h
    try erw [Category.id_comp] at h
    try erw [Category.id_comp] at h
    try erw [Category.comp_id] at h
    try erw [Category.comp_id] at h
    exact h
  have hκ : ∀ {B1 C1 : StackInGroupoids.{0}} (f1 : StackInGroupoids.Hom B1 B)
      (g1 : StackInGroupoids.Hom C1 B) (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (u : (twoFibreProductStack f1 g1).toSchPseudofunctor.obj V),
      (((twoFibreProductComm f1 g1).inv.as.app V).toNatTrans.app u) ≫
        (((twoFibreProductComm f1 g1).hom.as.app V).toNatTrans.app u) = 𝟙 _ := by
    intro B1 C1 f1 g1 V u
    have h := congrArg (fun β => (β.as.app V).toNatTrans.app u) (twoFibreProductComm f1 g1).inv_hom_id
    exact h
  have hv : fib[snd(p,q),⟨op S⟩].obj (((pulledFamilyMap p q p' g b c).app ⟨op S⟩).toFunctor.obj w') =
      fib[snd(b,q),⟨op S⟩].obj (fib[snd(p',pulledCurves b q),⟨op S⟩].obj w') :=
    twoFibreProductLift_app_obj_snd p q (fst(p',pulledCurves b q) ≫ g) (snd(p',pulledCurves b q) ≫ snd(b,q)) (Bicategory.associator (B := SchPseudofunctor.{0}) _ g p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ p' b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm p' (pulledCurves b q)) b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (twoFibreProductComm b q) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ q).symm) ⟨op S⟩ w'
  have hκL : (((twoFibreProductComm p q).inv.as.app ⟨op S⟩).toNatTrans.app (((pulledFamilyMap p q p' g b c).app ⟨op S⟩).toFunctor.obj w')) ≫
      (((c.hom.as.app ⟨op S⟩).toNatTrans.app (fib[fst(p',pulledCurves b q),⟨op S⟩].obj w')) ≫
        fib[b,⟨op S⟩].map (((twoFibreProductComm p' (pulledCurves b q)).hom.as.app ⟨op S⟩).toNatTrans.app w') ≫
        ((twoFibreProductComm b q).hom.as.app ⟨op S⟩).toNatTrans.app (fib[snd(p',pulledCurves b q),⟨op S⟩].obj w')) = 𝟙 _ := by
    rw [← hθ, hcomm]
    have h := congrArg (fun β => (β.as.app ⟨op S⟩).toNatTrans.app (((pulledFamilyMap p q p' g b c).app ⟨op S⟩).toFunctor.obj w')) (twoFibreProductComm p q).inv_hom_id
    exact h
  rw [CurveStackModel.point_eq, CurveStackModel.point_eq]
  simp only [hhom, Category.assoc, ← hfamcomp]
  rw [hκL, hκ b q ⟨op S⟩ (fib[snd(p',pulledCurves b q),⟨op S⟩].obj w')]
  try erw [hfamid]
  try erw [hfamid]
  try erw [Category.comp_id]
  try erw [Category.comp_id]
  try erw [Category.comp_id]
  try erw [Category.comp_id]
  rfl

end HodgeAtoms.Stack
