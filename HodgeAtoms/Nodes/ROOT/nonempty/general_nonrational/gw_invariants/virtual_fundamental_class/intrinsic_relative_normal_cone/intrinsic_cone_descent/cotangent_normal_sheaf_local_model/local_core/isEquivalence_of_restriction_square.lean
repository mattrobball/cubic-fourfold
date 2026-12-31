module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.fibre_product_equivalence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartEquiv

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.reduce
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.fibre_transition
public meta import HodgeAtoms.Blueprint.Attr
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

open HodgeAtoms.Cones
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false in
theorem isEquivalence_of_restriction_square
    {U V : Scheme.{0}} {X N Z : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : V ⟶ U) (cell : v ≅ HodgeAtoms.schemeStackMap h ≫ u)
    {q : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    (a : Z.toSchPseudofunctor ⟶ (twoFibreProductStack π u).toSchPseudofunctor)
    (aq : a ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π u ≅ q)
    (ha : ∀ T, (a.app T).toFunctor.IsEquivalence)
    (L : (twoFibreProductStack q (HodgeAtoms.schemeStackMap h)).toSchPseudofunctor ⟶
      (twoFibreProductStack π v).toSchPseudofunctor)
    (o : L ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π v ≅
      TauCeti.Stack.twoFiberProduct.snd.{1,0} q (HodgeAtoms.schemeStackMap h))
    (sq : L ≫ normalFibreRestriction π u v h cell.symm ≅
      TauCeti.Stack.twoFiberProduct.fst.{1,0} q (HodgeAtoms.schemeStackMap h) ≫ a)
    (T : Scheme.{0}) : (L.app ⟨op T⟩).toFunctor.IsEquivalence := by
  let t : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op T⟩
  let πT := (π.app t).toFunctor
  let uT := (u.app t).toFunctor
  let vT := (v.app t).toFunctor
  let hT := ((HodgeAtoms.schemeStackMap h).app t).toFunctor
  let qT := (q.app t).toFunctor
  let aT := (a.app t).toFunctor
  let LT := (L.app t).toFunctor
  let RT := ((normalFibreRestriction π u v h cell.symm).app t).toFunctor
  let sndU := CategoricalPullback.π₂ πT uT
  let cellT : vT ≅ hT ⋙ uT := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)
  let J : CategoricalPullback πT vT ⥤ CategoricalPullback sndU hT :=
    { obj := fun x => ⟨RT.obj x, x.snd, Iso.refl (hT.obj x.snd)⟩
      map := fun f => ⟨RT.map f, f.snd, by
        change hT.map f.snd ≫ 𝟙 _ = 𝟙 _ ≫ hT.map f.snd
        rw [Category.comp_id, Category.id_comp]⟩
      map_id := fun x => CategoricalPullback.hom_ext (RT.map_id x) rfl
      map_comp := fun f g => CategoricalPullback.hom_ext (RT.map_comp f g) rfl }
  have hR_iso (x : CategoricalPullback πT vT) :
      (RT.obj x).iso.hom = x.iso.hom ≫ cellT.hom.app x.snd := by
    have h1 : (RT.obj x).iso.hom =
        ((twoFibreProductComm.{0, 1} π v ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π v)
            cell.symm.symm ≪≫
          (α_ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π v) (schemeStackMap h) u).symm).hom.as.app
            t).toNatTrans.app x := rfl
    rw [h1]
    change x.iso.hom ≫ (cell.hom.as.app t).toNatTrans.app x.snd ≫ 𝟙 _ = _
    rw [Category.comp_id]
    simp only [cellT, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hJ_faithful : J.Faithful :=
    ⟨fun {x y} f₁ f₂ hf => CategoricalPullback.hom_ext
      (congrArg (fun m => m.fst.fst) hf) (congrArg (fun m => m.snd) hf)⟩
  have hJ_full : J.Full :=
    ⟨fun {x y} φ => by
      have hsnd : φ.fst.snd = hT.map φ.snd := by
        have hw := φ.w
        change φ.fst.snd ≫ 𝟙 _ = 𝟙 _ ≫ hT.map φ.snd at hw
        simpa only [Category.comp_id, Category.id_comp] using hw
      have hw : πT.map φ.fst.fst ≫ y.iso.hom = x.iso.hom ≫ vT.map φ.snd := by
        have hφw := φ.fst.w
        rw [hR_iso y, hR_iso x, hsnd] at hφw
        have hnat := cellT.hom.naturality φ.snd
        simp only [Functor.comp_map] at hnat
        apply (cancel_mono (cellT.hom.app y.snd)).mp
        calc (πT.map φ.fst.fst ≫ y.iso.hom) ≫ cellT.hom.app y.snd
            = πT.map φ.fst.fst ≫ y.iso.hom ≫ cellT.hom.app y.snd := Category.assoc _ _ _
          _ = (x.iso.hom ≫ cellT.hom.app x.snd) ≫ uT.map (hT.map φ.snd) := hφw
          _ = x.iso.hom ≫ cellT.hom.app x.snd ≫ uT.map (hT.map φ.snd) := Category.assoc _ _ _
          _ = x.iso.hom ≫ vT.map φ.snd ≫ cellT.hom.app y.snd := by rw [← hnat]
          _ = (x.iso.hom ≫ vT.map φ.snd) ≫ cellT.hom.app y.snd := (Category.assoc _ _ _).symm
      refine ⟨⟨φ.fst.fst, φ.snd, hw⟩, CategoricalPullback.hom_ext
        (CategoricalPullback.hom_ext rfl hsnd.symm) rfl⟩⟩
  have : aT.IsEquivalence := ha t
  have : IsDiscrete ((schemeStack U).toSchPseudofunctor.obj t) :=
    Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U) t
  let o' : aT ⋙ sndU ≅ qT ⋙ 𝟭 _ :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp aq t) ≪≫ (Functor.rightUnitor qT).symm
  let θ : hT ≅ hT ⋙ 𝟭 _ := (Functor.rightUnitor hT).symm
  let eJ₁ : J ⋙ CategoricalPullback.π₁ sndU hT ≅ RT :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      change RT.map f ≫ 𝟙 _ = 𝟙 _ ≫ RT.map f
      rw [Category.comp_id, Category.id_comp])
  let eJ₂ : J ⋙ CategoricalPullback.π₂ sndU hT ≅ CategoricalPullback.π₂ πT vT :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
      rw [Category.comp_id, Category.id_comp])
  let i₁ : (LT ⋙ J) ⋙ CategoricalPullback.π₁ sndU hT ≅ CategoricalPullback.π₁ qT hT ⋙ aT :=
    Functor.associator LT J (CategoricalPullback.π₁ sndU hT) ≪≫
      Functor.isoWhiskerLeft LT eJ₁ ≪≫
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq t)
  let i₂ : (LT ⋙ J) ⋙ CategoricalPullback.π₂ sndU hT ≅ CategoricalPullback.π₂ qT hT :=
    Functor.associator LT J (CategoricalPullback.π₂ sndU hT) ≪≫
      Functor.isoWhiskerLeft LT eJ₂ ≪≫
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp o t)
  have : (LT ⋙ J).IsEquivalence :=
    HodgeAtoms.Stack.isEquivalence_of_pullback_components o' θ (LT ⋙ J) i₁ i₂
      (fun _ => @Subsingleton.elim _ (IsDiscrete.subsingleton _ _) _ _)
  have hJ_ess : J.EssSurj :=
    ⟨fun y => ⟨LT.obj ((LT ⋙ J).objPreimage y), ⟨(LT ⋙ J).objObjPreimageIso y⟩⟩⟩
  have : J.IsEquivalence :=
    { faithful := hJ_faithful
      full := hJ_full
      essSurj := hJ_ess }
  exact Functor.isEquivalence_of_comp_right LT J

end CotangentLocal
end HodgeAtoms.Stack
