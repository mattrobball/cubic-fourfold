module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.«relative_cotangent_cech_square.relativeCechPowerMapIso»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_cech_powerhom_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.equivalence_hom_repr_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The swapped indexed power of the canonical lift of a chart square is
representable étale, given a representable étale chart map with the cell
compatibility of the presentation, the indexed powers at a finite index type,
and representable étaleness of the power comparison and of its swap. -/
@[blueprint "cech_level_powered_chart_lift_rep_etale"]
theorem cechLevel_poweredChartLift_repEtale {X0 S0 V0 W0 : SchPseudofunctor.{u}}
    {f : X0 ⟶ S0} {t : V0 ⟶ S0} {s : W0 ⟶ X0} {b : W0 ⟶ V0}
    (θ : s ≫ f ≅ b ≫ t)
    (r0 : W0 ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)
    (ex : r0 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t ≅ s)
    (es : r0 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t ≅ b)
    (hcell : Bicategory.whiskerRightIso ex f ≪≫ θ =
      Bicategory.associator r0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t) f ≪≫
        Bicategory.whiskerLeftIso r0 (twoFibreProductComm.{u, u + 1} f t) ≪≫
          (Bicategory.associator r0 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) t).symm ≪≫
            Bicategory.whiskerRightIso es t)
    (het : IsRepresentableWith (HoldsViaSome @Etale) r0)
    (I : Type) [Finite I]
    (hψrep : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t)
        (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t))
        (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))
        (relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t))))
    (hswaprep : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t))) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (relativeCechPowerHom I t) (relativeCechPowerHom I f)
        (relativeCechPowerHom I b) (relativeCechPowerHom I s)
        (relativeCechPowerMapIso I θ).symm) := by
  let canon := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f t s b θ
  let iso0 : r0 ≅ canon :=
    TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f t
      (ex ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f t s b θ).symm)
      (es ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t s b θ).symm)
      (by
        have h := congrArg Iso.hom hcell
        simp only [Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
          Iso.trans_hom, Iso.symm_hom, twoFibreProductComm] at h
        show (ex ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f t s b θ).symm).hom ▷ f ≫
            (Bicategory.associator _ _ _).hom ≫
              (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f t s b θ) ◁
                (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f t).hom ≫
              (Bicategory.associator _ _ _).inv =
          (Bicategory.associator _ _ _).hom ≫ r0 ◁
              (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f t).hom ≫
            (Bicategory.associator _ _ _).inv ≫
            (es ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t s b θ).symm).hom ▷ t
        rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} f t s b θ]
        simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.comp_whiskerRight,
          Bicategory.comp_whiskerLeft, Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
          Bicategory.hom_inv_whiskerRight_assoc, Bicategory.inv_hom_whiskerRight_assoc,
          Bicategory.hom_inv_whiskerRight, Bicategory.inv_hom_whiskerRight,
          Category.comp_id, Category.id_comp]
        refine Eq.trans (b := (ex.hom ▷ f ≫ θ.hom) ≫
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t s b θ).inv ▷ t) ?_ ?_
        · simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
            Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
            Bicategory.hom_inv_whiskerRight_assoc, Bicategory.inv_hom_whiskerRight_assoc,
            Bicategory.hom_inv_whiskerRight, Bicategory.inv_hom_whiskerRight,
            ← Bicategory.comp_whiskerRight, Bicategory.id_whiskerRight,
            Category.comp_id, Category.id_comp]
        · simp only [← Category.assoc, h])
  have hetCanon : IsRepresentableWith (HoldsViaSome @Etale) canon :=
    isRepresentableWith_of_iso iso0 het
  have hetPowCanon : IsRepresentableWith (HoldsViaSome @Etale)
      (relativeCechPowerHom I canon) :=
    relativeCechPowerHom_etale canon hetCanon
  let ψ : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).comp (catPower I)) ⟶
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t)) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (relativeCechPowerHom I f) (relativeCechPowerHom I t)
      (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t))
      (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))
      (relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t))
  let achC : (W0.comp (catPower I)) ⟶
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t)) :=
    (relativeCechPowerHom I canon).vcomp ψ
  have hetAchC : IsRepresentableWith (HoldsViaSome @Etale) achC :=
    compositionRepresentableEtale _ _ hetPowCanon hψrep
  let Lpow : (W0.comp (catPower I)) ⟶
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t)) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (relativeCechPowerHom I f) (relativeCechPowerHom I t)
      (relativeCechPowerHom I s) (relativeCechPowerHom I b)
      (relativeCechPowerMapIso I θ)
  let e1 : achC ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t) ≅
      Lpow ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t) :=
    (Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u}
            (relativeCechPowerHom I f) (relativeCechPowerHom I t)
            (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t))
            (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))
            (relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t))) ≪≫
        relativeCechPowerMapIso I
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f t s b θ) ≪≫
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u}
          (relativeCechPowerHom I f) (relativeCechPowerHom I t)
          (relativeCechPowerHom I s) (relativeCechPowerHom I b)
          (relativeCechPowerMapIso I θ)).symm)
  let e2 : achC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t) ≅
      Lpow ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t) :=
    (Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u}
            (relativeCechPowerHom I f) (relativeCechPowerHom I t)
            (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t))
            (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))
            (relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t))) ≪≫
        relativeCechPowerMapIso I
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t s b θ) ≪≫
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u}
          (relativeCechPowerHom I f) (relativeCechPowerHom I t)
          (relativeCechPowerHom I s) (relativeCechPowerHom I b)
          (relativeCechPowerMapIso I θ)).symm)
  let iso1 : achC ≅ Lpow :=
    TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} (φ := achC) (ψ := Lpow)
      (relativeCechPowerHom I f) (relativeCechPowerHom I t) e1 e2
      (by
        ext W k
        have h1 : ((e1.hom.as.app W).toNatTrans.app k) = 𝟙 _ := by
          have hf2 : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) (relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t))).hom.as.app W).toNatTrans.app
              (((relativeCechPowerHom I canon).app W).toFunctor.obj k) = 𝟙 _ := rfl
          have hf3 : (((relativeCechPowerMapIso I (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f t s b θ) ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).symm).hom.as.app W).toNatTrans.app k) = 𝟙 _ := by
            funext i
            simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
              Iso.trans_hom, Iso.symm_hom, CategoryTheory.Cat.Hom₂.comp_app]
            change ((relativeCechPowerMapIso I (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f t s b θ)).hom.as.app W).toNatTrans.app k i ≫
                (((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).inv.as.app W).toNatTrans.app k) i = _
            rw [relativeCechPowerMapIso_hom_app]
            have hh1 : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f t s b θ).hom.as.app W).toNatTrans.app (k i) = 𝟙 _ := rfl
            have hh2 : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).inv.as.app W).toNatTrans.app k i = 𝟙 _ := rfl
            rw [hh1, hh2]
            erw [CategoryTheory.Category.comp_id, CategoryTheory.Pi.id_apply]
            rfl
          simp only [e1,
            CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
            Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
          change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) (relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t))).hom.as.app W).toNatTrans.app
              (((relativeCechPowerHom I canon).app W).toFunctor.obj k) ≫
            (((relativeCechPowerMapIso I (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f t s b θ) ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).symm).hom.as.app W).toNatTrans.app k) = 𝟙 _
          rw [hf2, hf3]
          erw [CategoryTheory.Category.comp_id]
          exact CategoryTheory.Category.comp_id _
        have h2 : ((e2.hom.as.app W).toNatTrans.app k) = 𝟙 _ := by
          have hf2 : ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) (relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t))).hom.as.app W).toNatTrans.app
              (((relativeCechPowerHom I canon).app W).toFunctor.obj k) = 𝟙 _ := rfl
          have hf3 : (((relativeCechPowerMapIso I (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t s b θ) ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).symm).hom.as.app W).toNatTrans.app k) = 𝟙 _ := by
            funext i
            simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
              Iso.trans_hom, Iso.symm_hom, CategoryTheory.Cat.Hom₂.comp_app]
            change ((relativeCechPowerMapIso I (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t s b θ)).hom.as.app W).toNatTrans.app k i ≫
                (((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).inv.as.app W).toNatTrans.app k) i = _
            rw [relativeCechPowerMapIso_hom_app]
            have hh1 : ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t s b θ).hom.as.app W).toNatTrans.app (k i) = 𝟙 _ := rfl
            have hh2 : ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).inv.as.app W).toNatTrans.app k i = 𝟙 _ := rfl
            rw [hh1, hh2]
            erw [CategoryTheory.Category.comp_id, CategoryTheory.Pi.id_apply]
            rfl
          simp only [e2,
            CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
            Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
          change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) (relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t))).hom.as.app W).toNatTrans.app
              (((relativeCechPowerHom I canon).app W).toFunctor.obj k) ≫
            (((relativeCechPowerMapIso I (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t s b θ) ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).symm).hom.as.app W).toNatTrans.app k) = 𝟙 _
          rw [hf2, hf3]
          erw [CategoryTheory.Category.comp_id]
          exact CategoryTheory.Category.comp_id _
        have hL : ((Lpow.app W).toFunctor.obj k).iso.hom =
            ((relativeCechPowerMapIso I θ).hom.as.app W).toNatTrans.app k := rfl
        have hA : ((achC.app W).toFunctor.obj k).iso.hom =
            ((relativeCechPowerMapIso I θ).hom.as.app W).toNatTrans.app k := by
          funext i
          change (((ψ.app W).toFunctor.obj
            (((relativeCechPowerHom I canon).app W).toFunctor.obj k)).iso.hom) i = _
          have h1 : (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
                (relativeCechPowerHom I f) (relativeCechPowerHom I t)
                (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t))
                (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))
                (relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t))).app W).toFunctor.obj
              (((relativeCechPowerHom I canon).app W).toFunctor.obj k)).iso.hom =
              ((relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t)).hom.as.app W).toNatTrans.app
                (((relativeCechPowerHom I canon).app W).toFunctor.obj k) :=
            TauCeti.Stack.twoFiberProduct.liftIso_hom _ _ _ _ _ _ _
          rw [h1, relativeCechPowerMapIso_hom_app]
          change ((twoFibreProductComm.{u, u + 1} f t).hom.as.app W).toNatTrans.app
              (((canon).app W).toFunctor.obj (k i)) = _
          simp only [twoFibreProductComm]
          rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
          have h2 : (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f t s b θ).app W).toFunctor.obj
                (k i)).iso.hom =
              (θ.hom.as.app W).toNatTrans.app (k i) :=
            TauCeti.Stack.twoFiberProduct.liftIso_hom _ _ _ _ _ _ _
          rw [h2]
          exact (relativeCechPowerMapIso_hom_app I θ W k i).symm
        change ((relativeCechPowerHom I f).app W).toFunctor.map
              ((e1.hom.as.app W).toNatTrans.app k) ≫ 𝟙 _ ≫
            ((Lpow.app W).toFunctor.obj k).iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ ((achC.app W).toFunctor.obj k).iso.hom ≫ 𝟙 _ ≫
            ((relativeCechPowerHom I t).app W).toFunctor.map
              ((e2.hom.as.app W).toNatTrans.app k)
        rw [h1, h2, hL, hA]
        erw [CategoryTheory.Functor.map_id]
        erw [CategoryTheory.Functor.map_id]
        exact (CategoryTheory.Category.id_comp _).trans (by
          repeat' erw [CategoryTheory.Category.comp_id]
          repeat' erw [CategoryTheory.Category.id_comp]
          repeat' erw [CategoryTheory.Category.comp_id]))
  have hetLpow : IsRepresentableWith (HoldsViaSome @Etale) Lpow :=
    isRepresentableWith_of_iso iso1 hetAchC
  let Lswap : (W0.comp (catPower I)) ⟶
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (relativeCechPowerHom I t) (relativeCechPowerHom I f)) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (relativeCechPowerHom I t) (relativeCechPowerHom I f)
      (relativeCechPowerHom I b) (relativeCechPowerHom I s)
      (relativeCechPowerMapIso I θ).symm
  let e1s : (Lpow ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t)) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechPowerHom I t) (relativeCechPowerHom I f) ≅
      Lswap ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (relativeCechPowerHom I t) (relativeCechPowerHom I f) :=
    (Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _
          (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u}
            (relativeCechPowerHom I f) (relativeCechPowerHom I t)) ≪≫
        TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u}
          (relativeCechPowerHom I f) (relativeCechPowerHom I t) _ _ _ ≪≫
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u}
          (relativeCechPowerHom I t) (relativeCechPowerHom I f) _ _ _).symm)
  let e2s : (Lpow ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t)) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechPowerHom I t) (relativeCechPowerHom I f) ≅
      Lswap ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechPowerHom I t) (relativeCechPowerHom I f) :=
    (Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _
          (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u}
            (relativeCechPowerHom I f) (relativeCechPowerHom I t)) ≪≫
        TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u}
          (relativeCechPowerHom I f) (relativeCechPowerHom I t) _ _ _ ≪≫
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u}
          (relativeCechPowerHom I t) (relativeCechPowerHom I f) _ _ _).symm)
  let iso2 : Lpow ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t) ≅ Lswap :=
    TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u}
      (φ := Lpow ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t)) (ψ := Lswap)
      (relativeCechPowerHom I t) (relativeCechPowerHom I f) e1s e2s

      (by
        ext W k
        have hs1 : ((e1s.hom.as.app W).toNatTrans.app k) = 𝟙 _ := by
          have hf2 : ((TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t)).hom.as.app W).toNatTrans.app
              (((Lpow).app W).toFunctor.obj k) = 𝟙 _ := rfl
          have hf3 : (((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ) ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I t) (relativeCechPowerHom I f) (relativeCechPowerHom I b) (relativeCechPowerHom I s) (relativeCechPowerMapIso I θ).symm).symm).hom.as.app W).toNatTrans.app k) = 𝟙 _ := by
            funext i
            simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
              Iso.trans_hom, Iso.symm_hom, CategoryTheory.Cat.Hom₂.comp_app]
            change ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).hom.as.app W).toNatTrans.app k i ≫
                (((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I t) (relativeCechPowerHom I f) (relativeCechPowerHom I b) (relativeCechPowerHom I s) (relativeCechPowerMapIso I θ).symm).inv.as.app W).toNatTrans.app k) i = _
            have hh1 : ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).hom.as.app W).toNatTrans.app k i = 𝟙 _ := rfl
            have hh2 : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I t) (relativeCechPowerHom I f) (relativeCechPowerHom I b) (relativeCechPowerHom I s) (relativeCechPowerMapIso I θ).symm).inv.as.app W).toNatTrans.app k i = 𝟙 _ := rfl
            rw [hh1, hh2]
            erw [CategoryTheory.Category.comp_id, CategoryTheory.Pi.id_apply]
          simp only [e1s,
            CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
            Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
          change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t)).hom.as.app W).toNatTrans.app
              (((Lpow).app W).toFunctor.obj k) ≫
            (((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ) ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I t) (relativeCechPowerHom I f) (relativeCechPowerHom I b) (relativeCechPowerHom I s) (relativeCechPowerMapIso I θ).symm).symm).hom.as.app W).toNatTrans.app k) = 𝟙 _
          rw [hf2, hf3]
          erw [CategoryTheory.Category.comp_id]
          exact CategoryTheory.Category.comp_id _
        have hs2 : ((e2s.hom.as.app W).toNatTrans.app k) = 𝟙 _ := by
          have hf2 : ((TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t)).hom.as.app W).toNatTrans.app
              (((Lpow).app W).toFunctor.obj k) = 𝟙 _ := rfl
          have hf3 : (((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ) ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I t) (relativeCechPowerHom I f) (relativeCechPowerHom I b) (relativeCechPowerHom I s) (relativeCechPowerMapIso I θ).symm).symm).hom.as.app W).toNatTrans.app k) = 𝟙 _ := by
            funext i
            simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
              Iso.trans_hom, Iso.symm_hom, CategoryTheory.Cat.Hom₂.comp_app]
            change ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).hom.as.app W).toNatTrans.app k i ≫
                (((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I t) (relativeCechPowerHom I f) (relativeCechPowerHom I b) (relativeCechPowerHom I s) (relativeCechPowerMapIso I θ).symm).inv.as.app W).toNatTrans.app k) i = _
            have hh1 : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ)).hom.as.app W).toNatTrans.app k i = 𝟙 _ := rfl
            have hh2 : ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I t) (relativeCechPowerHom I f) (relativeCechPowerHom I b) (relativeCechPowerHom I s) (relativeCechPowerMapIso I θ).symm).inv.as.app W).toNatTrans.app k i = 𝟙 _ := rfl
            rw [hh1, hh2]
            erw [CategoryTheory.Category.comp_id, CategoryTheory.Pi.id_apply]
          simp only [e2s,
            CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
            Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
          change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t)).hom.as.app W).toNatTrans.app
              (((Lpow).app W).toFunctor.obj k) ≫
            (((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (relativeCechPowerHom I f) (relativeCechPowerHom I t) (relativeCechPowerHom I s) (relativeCechPowerHom I b) (relativeCechPowerMapIso I θ) ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (relativeCechPowerHom I t) (relativeCechPowerHom I f) (relativeCechPowerHom I b) (relativeCechPowerHom I s) (relativeCechPowerMapIso I θ).symm).symm).hom.as.app W).toNatTrans.app k) = 𝟙 _
          rw [hf2, hf3]
          erw [CategoryTheory.Category.comp_id]
          exact CategoryTheory.Category.comp_id _
        have hLswap : ((Lswap.app W).toFunctor.obj k).iso.hom =
            ((relativeCechPowerMapIso I θ).inv.as.app W).toNatTrans.app k := rfl
        have hA2 : (((Lpow ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
              (relativeCechPowerHom I f) (relativeCechPowerHom I t)).app W).toFunctor.obj k).iso.hom =
            ((relativeCechPowerMapIso I θ).inv.as.app W).toNatTrans.app k := by
          funext i
          change (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
              (relativeCechPowerHom I f) (relativeCechPowerHom I t)).app W).toFunctor.obj
            ((Lpow.app W).toFunctor.obj k)).iso.hom i = _
          have hh : (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
                (relativeCechPowerHom I f) (relativeCechPowerHom I t)).app W).toFunctor.obj
              ((Lpow.app W).toFunctor.obj k)).iso.hom =
              ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
                (relativeCechPowerHom I f) (relativeCechPowerHom I t)).inv.as.app W).toNatTrans.app
                ((Lpow.app W).toFunctor.obj k) :=
            TauCeti.Stack.twoFiberProduct.liftIso_hom _ _ _ _ _ _ _
          rw [hh, TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app]
          rfl
        change ((relativeCechPowerHom I t).app W).toFunctor.map
              ((e1s.hom.as.app W).toNatTrans.app k) ≫ 𝟙 _ ≫
            ((Lswap.app W).toFunctor.obj k).iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ (((Lpow ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
              (relativeCechPowerHom I f) (relativeCechPowerHom I t)).app W).toFunctor.obj k).iso.hom ≫ 𝟙 _ ≫
            ((relativeCechPowerHom I f).app W).toFunctor.map
              ((e2s.hom.as.app W).toNatTrans.app k)
        rw [hs1, hs2, hLswap, hA2]
        erw [CategoryTheory.Functor.map_id]
        erw [CategoryTheory.Functor.map_id]
        exact (CategoryTheory.Category.id_comp _).trans (by
          repeat' erw [CategoryTheory.Category.comp_id]
          repeat' erw [CategoryTheory.Category.id_comp]
          repeat' erw [CategoryTheory.Category.comp_id]))

  have hetSwap : IsRepresentableWith (HoldsViaSome @Etale)
      (Lpow.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
        (relativeCechPowerHom I f) (relativeCechPowerHom I t))) :=
    compositionRepresentableEtale _ _ hetLpow hswaprep
  exact isRepresentableWith_of_iso iso2 hetSwap

end HodgeAtoms.Stack
