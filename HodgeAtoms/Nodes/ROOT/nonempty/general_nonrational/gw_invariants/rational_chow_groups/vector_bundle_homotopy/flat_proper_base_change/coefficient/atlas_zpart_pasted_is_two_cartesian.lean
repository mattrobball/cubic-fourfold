module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- The scheme inverse-image square of `rAt` over `rA`, pasted with the
factorisation of `rA` through the 2-fibre product of `g` and a fibrewise fully
faithful `inclV`, is 2-Cartesian over the lift of the inclusion and `pA`.
Step of `stack_flat_proper_atlas_zpart_hchart_pullback_mul`. -/
@[blueprint "atlas_zpart_pasted_is_two_cartesian"]
theorem atlasZPartPastedIsTwoCartesian {T Y' Y V : StackInGroupoids.{u}}
    {AtSch ASch : Scheme.{u}}
    (inclT : StackInGroupoids.Hom T Y') (g : StackInGroupoids.Hom Y' Y)
    (inclV : StackInGroupoids.Hom V Y) (fac : StackInGroupoids.Hom T V)
    (hfac : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := T.toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      (inclT.vcomp g) (fac.vcomp inclV))
    (ι : AtSch ⟶ ASch)
    (rAt : StackInGroupoids.Hom (schemeStack AtSch) T)
    (rA : StackInGroupoids.Hom (schemeStack ASch) Y')
    (pA : (schemeStack ASch).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g inclV))
    (hrA : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack ASch).toSchPseudofunctor) (G := Y'.toSchPseudofunctor))
      rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g inclV)))
    (hsq : IsTwoCartesian rAt (HodgeAtoms.schemeStackMap ι) inclT rA)
    (hinclV : ∀ b : Scheme.{u}ᵒᵖ,
      ((inclV.app ⟨b⟩).toFunctor).FullyFaithful) :
    ∃ (liftT : StackInGroupoids.Hom T (twoFibreProductStack g inclV))
      (_ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := T.toSchPseudofunctor) (G := Y'.toSchPseudofunctor))
        (liftT.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g inclV)) inclT),
      IsTwoCartesian rAt (HodgeAtoms.schemeStackMap ι) liftT
        (show StackInGroupoids.Hom (schemeStack ASch) (twoFibreProductStack g inclV) from
          pA) := by
  let liftT : StackInGroupoids.Hom T (twoFibreProductStack g inclV) :=
    twoFibreProductLift.{u, u + 1, u, u + 1} g inclV inclT fac hfac
  let fstFP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g inclV
  let sndFP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g inclV
  obtain ⟨⟨_, _, _, P, k, l, β, hβ⟩, hP, hk, hl⟩ := hsq
  change P = (schemeStack AtSch).toSchPseudofunctor at hP
  subst P
  change HEq k rAt at hk
  change HEq l (HodgeAtoms.schemeStackMap ι) at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  let φ : (schemeStack AtSch).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} g inclV :=
    rAt.vcomp liftT
  let ψ : (schemeStack AtSch).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} g inclV :=
    (HodgeAtoms.schemeStackMap ι).vcomp pA
  let e₁ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack AtSch).toSchPseudofunctor) (G := Y'.toSchPseudofunctor))
      (φ.vcomp fstFP) (ψ.vcomp fstFP) :=
    Pseudofunctor.StrongTrans.associator rAt liftT fstFP ≪≫
      Bicategory.whiskerLeftIso rAt
        (twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} g inclV inclT fac hfac) ≪≫
      β ≪≫
      Bicategory.whiskerLeftIso (HodgeAtoms.schemeStackMap ι) (g := rA) (h := pA ≫ fstFP) hrA ≪≫
      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ι) pA fstFP).symm
  let e₁w : (φ ≫ fstFP) ≅ (ψ ≫ fstFP) := e₁
  let e₁g : (φ ≫ fstFP) ≫ g ≅ (ψ ≫ fstFP) ≫ g :=
    Bicategory.whiskerRightIso e₁w g
  let κ := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g inclV
  let eSndIncl : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack AtSch).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      ((φ.vcomp sndFP).vcomp inclV) ((ψ.vcomp sndFP).vcomp inclV) :=
    Pseudofunctor.StrongTrans.associator φ sndFP inclV ≪≫
      Bicategory.whiskerLeftIso φ κ.symm ≪≫
      (Pseudofunctor.StrongTrans.associator φ fstFP g).symm ≪≫
      e₁g ≪≫
      Pseudofunctor.StrongTrans.associator ψ fstFP g ≪≫
      Bicategory.whiskerLeftIso ψ κ ≪≫
      (Pseudofunctor.StrongTrans.associator ψ sndFP inclV).symm
  obtain ⟨e₂, he₂⟩ :=
    HodgeAtoms.IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF inclV
      (fun b => ⟨(hinclV b.as).full, (hinclV b.as).faithful⟩) eSndIncl
  let cellNew : φ ≅ ψ :=
    TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} g inclV e₁w e₂ (by
      rw [he₂]
      have hαinv :
          (α_ φ (TauCeti.Stack.twoFiberProduct.snd g inclV) inclV).inv =
            (Pseudofunctor.StrongTrans.associator φ
              (TauCeti.Stack.twoFiberProduct.snd g inclV) inclV).inv := rfl
      simp only [eSndIncl, e₁g, κ, fstFP, sndFP, hαinv, Iso.trans_hom, Iso.symm_hom,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
      rw [Iso.inv_hom_id_assoc (Pseudofunctor.StrongTrans.associator φ
        (TauCeti.Stack.twoFiberProduct.snd g inclV) inclV)]
      rw [Bicategory.whiskerLeft_hom_inv_assoc φ (TauCeti.Stack.twoFiberProduct.iso g inclV)]
      have hφfst :
          (α_ φ (TauCeti.Stack.twoFiberProduct.fst g inclV) g).hom =
            (Pseudofunctor.StrongTrans.associator φ
              (TauCeti.Stack.twoFiberProduct.fst g inclV) g).hom := rfl
      have hψfst :
          (α_ ψ (TauCeti.Stack.twoFiberProduct.fst g inclV) g).hom =
            (Pseudofunctor.StrongTrans.associator ψ
              (TauCeti.Stack.twoFiberProduct.fst g inclV) g).hom := rfl
      have hψsnd :
          (α_ ψ (TauCeti.Stack.twoFiberProduct.snd g inclV) inclV).inv =
            (Pseudofunctor.StrongTrans.associator ψ
              (TauCeti.Stack.twoFiberProduct.snd g inclV) inclV).inv := rfl
      rw [hφfst, hψfst, hψsnd]
      rw [Iso.hom_inv_id_assoc (Pseudofunctor.StrongTrans.associator φ
        (TauCeti.Stack.twoFiberProduct.fst g inclV) g)])
  refine ⟨liftT, twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} g inclV inclT fac hfac, ⟨{
    isGroupoidValued_source := fun S => T.isGroupoid S
    isGroupoidValued_target := fun S => (twoFibreProductStack g inclV).isGroupoid S
    isGroupoidValued_base := fun S => (schemeStack ASch).isGroupoid S
    apex := (schemeStack AtSch).toSchPseudofunctor
    fst := rAt
    snd := HodgeAtoms.schemeStackMap ι
    comm := cellNew
    isEquivalence := fun b => by
      let t := LocallyDiscrete.mk b
      let a := (rAt.app t).toFunctor
      let u := ((HodgeAtoms.schemeStackMap ι).app t).toFunctor
      let p := (liftT.app t).toFunctor
      let c := (pA.app t).toFunctor
      let αt : a ⋙ p ≅ u ⋙ c :=
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellNew t)
      change (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison a u p c αt).IsEquivalence
      let p2 := (inclT.app t).toFunctor
      let c2 := (rA.app t).toFunctor
      let α2 : a ⋙ p2 ≅ u ⋙ c2 :=
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)
      have hOld : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison a u p2 c2 α2).IsEquivalence := hβ b
      let K := Functor.id (↑((schemeStack ASch).toSchPseudofunctor.obj t))
      let M := (fstFP.app t).toFunctor
      haveI : ((inclV.app t).toFunctor).Full := (hinclV b).full
      haveI : ((inclV.app t).toFunctor).Faithful := (hinclV b).faithful
      haveI : M.Full := TauCeti.Stack.twoFiberProduct.full_fst_app.{u + 1, u} g inclV t
      haveI : M.Faithful :=
        TauCeti.Stack.twoFiberProduct.faithful_fst_app.{u + 1, u} g inclV t
      let iu : Functor.comp u K ≅ u := Functor.rightUnitor u
      let ip : Functor.comp p M ≅ p2 :=
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} g inclV inclT fac hfac) t)
      let ib : Functor.comp K c2 ≅ Functor.comp c M :=
        (Functor.leftUnitor c2).symm ≪≫
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hrA t)
      exact (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_iff_of_transfer
        a u p c αt u p2 c2 α2 K M iu ip ib (by
          intro x
          simp only [iu, ip, ib, α2, αt, Iso.trans_inv, Iso.symm_inv,
            Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv, NatTrans.comp_app]
          rw [Functor.rightUnitor_hom_app u x]
          rw [Functor.leftUnitor_hom_app c2 (u.obj x)]
          rw [c2.map_id (u.obj x)]
          erw [Category.comp_id, Category.comp_id]
          have hfstHom :=
            twoFibreProductLift_fstIso_hom_app.{u, u + 1, u, u + 1}
              g inclV inclT fac hfac t (a.obj x)
          have hfstComp :=
            Cat.Hom.hom_inv_id_toNatTrans_app
              (Pseudofunctor.StrongTrans.isoApp
                (twoFibreProductLift_fstIso.{u, u + 1, u, u + 1}
                  g inclV inclT fac hfac) t)
              (a.obj x)
          rw [Pseudofunctor.StrongTrans.isoApp_hom,
            Pseudofunctor.StrongTrans.isoApp_inv] at hfstComp
          rw [hfstHom] at hfstComp
          erw [Category.id_comp] at hfstComp
          rw [hfstComp]
          erw [Category.id_comp]
          rw [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_hom]
          rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          have hM :
              M.map ((cellNew.hom.as.app t).toNatTrans.app x) =
                (e₁.hom.as.app t).toNatTrans.app x := by
            have hwh : cellNew.hom ▷ fstFP = e₁.hom := by
              rw [TauCeti.Stack.twoFiberProduct.isoMk_hom]
              apply TauCeti.Stack.twoFiberProduct.homMk_whiskerRight_fst
            have happ := congrArg (fun m => (m.as.app t).toNatTrans.app x) hwh
            rw [Pseudofunctor.StrongTrans.whiskerRight_as_app] at happ
            erw [Cat.whiskerRight_app] at happ
            exact happ
          rw [hM]
          simp only [e₁, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.Hom₂.comp_app]
          have hAssoc₁ :
              ((Pseudofunctor.StrongTrans.associator rAt liftT fstFP).hom.as.app t).toNatTrans.app
                  x = 𝟙 _ := by
            change (Bicategory.associator (rAt.app t) (liftT.app t)
              (fstFP.app t)).hom.toNatTrans.app x = _
            exact Cat.associator_hom_app _ _ _ x
          have hFstW :
              (rAt.app t ◁
                  (twoFibreProductLift_fstIso.{u, u + 1, u, u + 1}
                    g inclV inclT fac hfac).hom.as.app t).toNatTrans.app x = 𝟙 _ := by
            erw [Cat.whiskerLeft_app]
            exact hfstHom
          have hHrW :
              ((HodgeAtoms.schemeStackMap ι).app t ◁ hrA.hom.as.app t).toNatTrans.app x =
                (hrA.hom.as.app t).toNatTrans.app (u.obj x) := by
            erw [Cat.whiskerLeft_app]
          have hAssoc₂ :
              ((Pseudofunctor.StrongTrans.associator
                  (HodgeAtoms.schemeStackMap ι) pA fstFP).inv.as.app t).toNatTrans.app x =
                𝟙 _ := by
            change (Bicategory.associator ((HodgeAtoms.schemeStackMap ι).app t) (pA.app t)
              (fstFP.app t)).inv.toNatTrans.app x = _
            exact Cat.associator_inv_app _ _ _ x
          rw [hAssoc₁, hFstW, hHrW, hAssoc₂]
          erw [Category.id_comp, Category.id_comp, Category.comp_id]
          rw [Category.assoc]
          have hHrCancel :=
            Cat.Hom.hom_inv_id_toNatTrans_app
              (Pseudofunctor.StrongTrans.isoApp hrA t) (u.obj x)
          rw [Pseudofunctor.StrongTrans.isoApp_hom,
            Pseudofunctor.StrongTrans.isoApp_inv] at hHrCancel
          rw [hHrCancel]
          erw [Category.comp_id]
          )).mpr hOld }, rfl, HEq.rfl, HEq.rfl⟩⟩

end HodgeAtoms.Stack
