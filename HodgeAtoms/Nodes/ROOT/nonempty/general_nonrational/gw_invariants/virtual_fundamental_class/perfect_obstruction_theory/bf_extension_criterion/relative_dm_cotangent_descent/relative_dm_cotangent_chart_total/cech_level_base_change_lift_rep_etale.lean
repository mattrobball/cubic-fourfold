module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_chart_level_target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.equivalence_hom_repr_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Base change of a canonical lift along a map into the first factor: if the
canonical lift of `u` and `b` over the square `θ` is representable étale, and
the first factor and the base of the base change have groupoid fibres, then
the canonical lift of the first projection and the second projection followed
by `b`, with the pasted cell, is representable étale. -/
@[blueprint "cech_level_base_change_lift_rep_etale"]
theorem cechLevel_baseChangeLift_repEtale {D Y V T U : SchPseudofunctor.{u}}
    {u : U ⟶ Y} {b : U ⟶ V} {p : Y ⟶ T} {v : V ⟶ T}
    (θ : u ≫ p ≅ b ≫ v) (d : D ⟶ Y)
    (hach : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} v p b u θ.symm))
    (hY : IsGroupoidValued Y) (hD : IsGroupoidValued D) (hV : IsGroupoidValued V) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (d ≫ p) v
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d u)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u ≫ b)
        ((Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d u) p ≪≫
            Bicategory.associator _ _ _ ≪≫
              Bicategory.whiskerLeftIso
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u) θ ≪≫
                (Bicategory.associator _ _ _).symm)) := by
  let ach : U ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} v p :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} v p b u θ.symm
  let hg : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v p ≅ u :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} v p b u θ.symm
  let BC : (TauCeti.Stack.twoFiberProduct.{u + 1, u} u d) ⟶
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} v (d.vcomp p)) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} v (d.vcomp p)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} u d ≫ ach ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} u d)
      ((Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _
          ((Bicategory.associator _ _ _) ≪≫
            Bicategory.whiskerLeftIso _
              (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p)) ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg p) ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} u d) p ≪≫
        (Bicategory.associator _ _ _)))
  have hBC : IsRepresentableWith (HoldsViaSome @Etale) BC :=
    cechLevelLift_repEtale d ach hach hg hV hD
  haveI hswapDu : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor).IsEquivalence := by
    intro W
    rw [TauCeti.Stack.twoFiberProduct.swap_app_toFunctor]
    exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_swap _ _
  have hpre : IsRepresentableWith (HoldsViaSome @Etale)
      ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).vcomp BC) := by
    have h := IsRepresentableWith.comp_equivalence
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).equivalenceOfIsEquivalence hBC
    rwa [CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
  have hgcd1 : IsGroupoidValued
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} v (d ≫ p)) := by
    intro W
    haveI := hV W
    haveI := hD W
    infer_instance
  have hgcd2 : IsGroupoidValued
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (d ≫ p) v) := by
    intro W
    haveI := hD W
    haveI := hV W
    infer_instance
  haveI hswapT : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} v (d ≫ p)).app W).toFunctor).IsEquivalence := by
    intro W
    rw [TauCeti.Stack.twoFiberProduct.swap_app_toFunctor]
    exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_swap _ _
  have hswap : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} v (d ≫ p)) := by
    have h := equivalenceHom_reprEtale
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} v (d ≫ p)).equivalenceOfIsEquivalence
      hgcd1 hgcd2
    rwa [CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
  let BCsw : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d u) ⟶
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (d ≫ p) v) :=
    ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u) ≫ BC) ≫
      TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} v (d ≫ p)
  have hBCsw : IsRepresentableWith (HoldsViaSome @Etale) BCsw :=
    compositionRepresentableEtale _ _ hpre hswap
  let spec : (TauCeti.Stack.twoFiberProduct.{u + 1, u} d u) ⟶
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (d ≫ p) v) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (d ≫ p) v
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d u)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u ≫ b)
      ((Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d u) p ≪≫
          Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u) θ ≪≫
              (Bicategory.associator _ _ _).symm)
  let e1 : BCsw ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (d ≫ p) v ≅
      spec ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (d ≫ p) v :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _
        (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} v (d ≫ p)) ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} v (d.vcomp p) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} u d ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} u d) ((Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ((Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p)) ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg p) ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} u d) p ≪≫ (Bicategory.associator _ _ _)))) ≪≫
      TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} d u ≪≫
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (d ≫ p) v (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d u) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u ≫ b) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d u) p ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u) θ ≪≫ (Bicategory.associator _ _ _).symm)).symm
  let e2 : BCsw ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (d ≫ p) v ≅
      spec ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (d ≫ p) v :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _
        (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} v (d ≫ p)) ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} v (d.vcomp p) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} u d ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} u d) ((Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ((Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p)) ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg p) ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} u d) p ≪≫ (Bicategory.associator _ _ _)))) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} d u) _ ≪≫
      Bicategory.whiskerLeftIso _
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} v p b u θ.symm) ≪≫
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (d ≫ p) v (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d u) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u ≫ b) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d u) p ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u) θ ≪≫ (Bicategory.associator _ _ _).symm)).symm
  let isoBC : BCsw ≅ spec :=
    TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} (φ := BCsw) (ψ := spec)
      (d ≫ p) v e1 e2
      (by
        ext W k
        have hs1 : ((e1.hom.as.app W).toNatTrans.app k) = 𝟙 _ := by
          have hfA : ((TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} v (d ≫ p)).hom.as.app W).toNatTrans.app
              (((BC).app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k)) = 𝟙 _ := rfl
          have hfB : ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} v (d.vcomp p) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} u d ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} u d) ((Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ((Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p)) ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg p) ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} u d) p ≪≫ (Bicategory.associator _ _ _)))).hom.as.app W).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k) = 𝟙 _ := rfl
          have hfC : ((TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} d u).hom.as.app W).toNatTrans.app k = 𝟙 _ := rfl
          have hfD : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (d ≫ p) v (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d u) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u ≫ b) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d u) p ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u) θ ≪≫ (Bicategory.associator _ _ _).symm)).inv.as.app W).toNatTrans.app k = 𝟙 _ := rfl
          simp only [e1,
            CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_inv_as_app,
            Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} v (d ≫ p)).hom.as.app W).toNatTrans.app
              (((BC).app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k)) ≫ 𝟙 _ ≫
            ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} v (d.vcomp p) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} u d ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} u d) ((Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ((Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p)) ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg p) ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} u d) p ≪≫ (Bicategory.associator _ _ _)))).hom.as.app W).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k) ≫
            ((TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} d u).hom.as.app W).toNatTrans.app k ≫
            ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (d ≫ p) v (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d u) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u ≫ b) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d u) p ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u) θ ≪≫ (Bicategory.associator _ _ _).symm)).inv.as.app W).toNatTrans.app k = 𝟙 _
          rw [hfA, hfB, hfC, hfD]
          repeat' erw [CategoryTheory.Category.comp_id]
        have hs2 : ((e2.hom.as.app W).toNatTrans.app k) = 𝟙 _ := by
          have hfA : ((TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} v (d ≫ p)).hom.as.app W).toNatTrans.app
              (((BC).app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k)) = 𝟙 _ := rfl
          have hfB : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} v (d.vcomp p) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} u d ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} u d) ((Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ((Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p)) ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg p) ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} u d) p ≪≫ (Bicategory.associator _ _ _)))).hom.as.app W).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k) = 𝟙 _ := rfl
          have hfC : ((TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} d u).hom.as.app W).toNatTrans.app k = 𝟙 _ := rfl
          have hfD : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} v p b u θ.symm).hom.as.app W).toNatTrans.app k.snd = 𝟙 _ := rfl
          have hfE : ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (d ≫ p) v (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d u) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u ≫ b) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d u) p ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u) θ ≪≫ (Bicategory.associator _ _ _).symm)).inv.as.app W).toNatTrans.app k = 𝟙 _ := rfl
          simp only [e2,
            CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_inv_as_app,
            Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} v (d ≫ p)).hom.as.app W).toNatTrans.app
              (((BC).app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k)) ≫ 𝟙 _ ≫
            ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} v (d.vcomp p) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} u d ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} u d) ((Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ((Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p)) ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg p) ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} u d) p ≪≫ (Bicategory.associator _ _ _)))).hom.as.app W).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k) ≫ 𝟙 _ ≫
            ((ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p).app W).toFunctor.map
              (((TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} d u).hom.as.app W).toNatTrans.app k) ≫
            ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} v p b u θ.symm).hom.as.app W).toNatTrans.app k.snd ≫
            ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (d ≫ p) v (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} d u) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u ≫ b) ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d u) p ≪≫ Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u) θ ≪≫ (Bicategory.associator _ _ _).symm)).inv.as.app W).toNatTrans.app k = 𝟙 _
          rw [hfA, hfB, hfC, hfD, hfE]
          erw [CategoryTheory.Functor.map_id]
          repeat' erw [CategoryTheory.Category.comp_id]
        have hspec : ((spec.app W).toFunctor.obj k).iso.hom =
            (p.app W).toFunctor.map k.iso.hom ≫ (θ.hom.as.app W).toNatTrans.app k.snd := by
          have h1 : ((spec.app W).toFunctor.obj k).iso.hom =
              (((Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} d u) p ≪≫
          Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} d u) θ ≪≫
              (Bicategory.associator _ _ _).symm).hom.as.app W).toNatTrans.app k :=
            TauCeti.Stack.twoFiberProduct.liftIso_hom _ _ _ _ _ _ _
          rw [h1]
          simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
            CategoryTheory.Pseudofunctor.StrongTrans.associator_inv_as_app,
            Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
            CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
            CategoryTheory.Cat.whiskerRight_app, twoFibreProductComm]
          change 𝟙 _ ≫ (p.app W).toFunctor.map k.iso.hom ≫ 𝟙 _ ≫
            (θ.hom.as.app W).toNatTrans.app k.snd ≫ 𝟙 _ = _
          repeat' erw [CategoryTheory.Category.comp_id]
          repeat' erw [CategoryTheory.Category.id_comp]
        have hachiso : ((ach.app W).toFunctor.obj k.snd).iso.hom =
            (θ.inv.as.app W).toNatTrans.app k.snd :=
          TauCeti.Stack.twoFiberProduct.liftIso_hom _ _ _ _ _ _ _
        have hBCiso : ((BC.app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k)).iso.hom =
            (θ.inv.as.app W).toNatTrans.app k.snd ≫ (p.app W).toFunctor.map k.iso.inv := by
          have h1 : ((BC.app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k)).iso.hom =
              (((Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _
          ((Bicategory.associator _ _ _) ≪≫
            Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p)) ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg p) ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} u d) p ≪≫
        (Bicategory.associator _ _ _))).hom.as.app W).toNatTrans.app (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k) :=
            TauCeti.Stack.twoFiberProduct.liftIso_hom _ _ _ _ _ _ _
          rw [h1]
          have hhg : (hg.hom.as.app W).toNatTrans.app k.snd = 𝟙 _ := rfl
          simp [hhg, hachiso, TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
          erw [CategoryTheory.Cat.whiskerLeft_app, CategoryTheory.Cat.whiskerRight_app,
            CategoryTheory.Cat.whiskerRight_app,
            TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
            TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
          erw [hachiso, hhg]
          erw [CategoryTheory.Functor.map_id]
          repeat' erw [CategoryTheory.Category.comp_id]
          repeat' erw [CategoryTheory.Category.id_comp]
          rfl
        have hθ : (θ.inv.as.app W).toNatTrans.app k.snd ≫
            (θ.hom.as.app W).toNatTrans.app k.snd = 𝟙 _ := by
          have hh := congrArg (fun m => (m.as.app W).toNatTrans.app k.snd) θ.inv_hom_id
          simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Cat.Hom₂.comp_app] at hh
          exact hh
        have hBCinv : ((BC.app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k)).iso.inv =
            (p.app W).toFunctor.map k.iso.hom ≫ (θ.hom.as.app W).toNatTrans.app k.snd := by
          apply (CategoryTheory.cancel_epi
            (((BC).app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k)).iso.hom).mp
          rw [Iso.hom_inv_id, hBCiso]
          exact hθ.symm.trans (by
            calc (θ.inv.as.app W).toNatTrans.app k.snd ≫ (θ.hom.as.app W).toNatTrans.app k.snd
                = (θ.inv.as.app W).toNatTrans.app k.snd ≫
                    ((p.app W).toFunctor.map k.iso.inv ≫ (p.app W).toFunctor.map k.iso.hom) ≫
                    (θ.hom.as.app W).toNatTrans.app k.snd := by
                  erw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
                    CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
              _ = ((θ.inv.as.app W).toNatTrans.app k.snd ≫ (p.app W).toFunctor.map k.iso.inv) ≫
                    ((p.app W).toFunctor.map k.iso.hom ≫ (θ.hom.as.app W).toNatTrans.app k.snd) := by
                  erw [CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc])
        have hBCswiso : ((BCsw.app W).toFunctor.obj k).iso.hom =
            (p.app W).toFunctor.map k.iso.hom ≫ (θ.hom.as.app W).toNatTrans.app k.snd := by
          change (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} v (d ≫ p)).app W).toFunctor.obj
            (((BC).app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k))).iso.hom = _
          have hh : (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} v (d ≫ p)).app W).toFunctor.obj
                (((BC).app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k))).iso.hom =
              ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v (d ≫ p)).inv.as.app W).toNatTrans.app
                (((BC).app W).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} d u).app W).toFunctor.obj k)) :=
            TauCeti.Stack.twoFiberProduct.liftIso_hom _ _ _ _ _ _ _
          rw [hh, TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app, hBCinv]
        change (((d ≫ p).app W).toFunctor.map ((e1.hom.as.app W).toNatTrans.app k)) ≫ 𝟙 _ ≫
            ((spec.app W).toFunctor.obj k).iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ ((BCsw.app W).toFunctor.obj k).iso.hom ≫ 𝟙 _ ≫
            ((v.app W).toFunctor.map ((e2.hom.as.app W).toNatTrans.app k))
        rw [hs1, hs2, hspec, hBCswiso]
        erw [CategoryTheory.Functor.map_id]
        erw [CategoryTheory.Functor.map_id]
        exact (CategoryTheory.Category.id_comp _).trans (by
          repeat' erw [CategoryTheory.Category.comp_id]
          repeat' erw [CategoryTheory.Category.id_comp]
          repeat' erw [CategoryTheory.Category.comp_id]))
  exact isRepresentableWith_of_iso isoBC hBCsw

end HodgeAtoms.Stack
