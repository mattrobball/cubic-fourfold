module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))
attribute [local instance] uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option hygiene false in
local notation "Fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{u+1,u} p q
set_option hygiene false in
local notation "Snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p q

/-- On the identity chart point, the map from the restricted moduli stack
to the universal curve carries the restricted lift to the point defined
by evaluation. -/
theorem traceKernel_chart_evaluation_point
    {X B C : StackInGroupoids.{u}} {T V : Scheme.{u}}
    (p : StackInGroupoids.Hom X B) (q : StackInGroupoids.Hom C B)
    (h : Rep T ⟶ B.toSchPseudofunctor)
    (r : Rep V ⟶ (twoFibreProductStack q h).toSchPseudofunctor)
    (b : V ⟶ T) (eb : r ≫ Snd(q,h) ≅ schemeStackMap b)
    (x : X.toSchPseudofunctor.obj ⟨op T⟩)
    (η : (component p T).obj x ≅ TestPoint h T) :
    let hu : Rep V ⟶ B.toSchPseudofunctor := schemeStackMap b ≫ h
    let z := TestPoint r V
    let I : (Rep T).obj ⟨op T⟩ := ULift.up (Discrete.mk (𝟙 T))
    let J : (Rep V).obj ⟨op V⟩ := ULift.up (Discrete.mk (𝟙 V))
    let e : (component (schemeStackMap b) V).obj J ≅ (restrict (schemeStack T) b).obj I :=
      eqToIso (congrArg (fun f : V ⟶ T => ULift.up (Discrete.mk f))
        ((Category.id_comp b).trans (Category.comp_id b).symm))
    let β := (Cat.Hom.toNatIso (p.naturality b.op.toLoc)).app x ≪≫
      (restrict B b).mapIso η ≪≫ ((Cat.Hom.toNatIso (h.naturality b.op.toLoc)).app I).symm
    let pt : CategoricalPullback (component p V) (component hu V) :=
      ⟨(restrict X b).obj x, J, β ≪≫ (component h V).mapIso e.symm⟩
    let c := r ≫ Fst(q,h)
    let δ : c ≫ q ≅ hu := (α_ r _ _) ≪≫
      Bicategory.whiskerLeftIso r (twoFibreProductComm q h) ≪≫
      (α_ r _ _).symm ≪≫ Bicategory.whiskerRightIso eb h
    let l := Fst(p,hu)
    let s := Snd(p,hu)
    let θ : l ≫ p ≅ (s ≫ c) ≫ q :=
      twoFibreProductComm p hu ≪≫ Bicategory.whiskerLeftIso s δ.symm ≪≫ (α_ s c q).symm
    let m := twoFibreProductLift.{u,u+1,u,u+1} p q l (s ≫ c) θ
    ∀ (ept : (restrict (schemeStack T) b).obj I ≅ z.snd),
      (component m V).obj pt =
        (⟨(restrict X b).obj x, z.fst, β ≪≫ (component h V).mapIso ept ≪≫ z.iso.symm⟩ :
          CategoricalPullback (component p V) (component q V)) := by
  intro hu z I J e β pt c δ l s θ m ept
  let k' : (component (schemeStackMap b) V).obj J ⟶ z.snd :=
    (eb.inv.as.app ⟨op V⟩).toNatTrans.app J
  have hk : e.inv ≫ k' = ept.hom := by
    exact Subsingleton.elim (α := (_ : ULift.{u+1} (Discrete (V ⟶ T))) ⟶ _) _ _
  have heq : ((component m V).obj pt).iso =
      β ≪≫ (component h V).mapIso ept ≪≫ z.iso.symm := by
    apply Iso.ext
    change (β.hom ≫ (component h V).map e.inv) ≫
        ((((component h V).map k' ≫ 𝟙 _) ≫ z.iso.inv) ≫ 𝟙 _) ≫ 𝟙 _ =
      β.hom ≫ (component h V).map ept.hom ≫ z.iso.inv
    simp only [Category.assoc, Category.comp_id]
    erw [← Functor.map_comp_assoc, hk]
  exact congrArg (fun a => (⟨(restrict X b).obj x, z.fst, a⟩ :
    CategoricalPullback (component p V) (component q V))) heq

end HodgeAtoms.Stack
