module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta_of_unique_aux1c
import StacksFrontier.AlgebraicGeometry.Stacks.LimitPreservingCanonicalCellStage

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Left-associated composition of two `eqToHom`s collapses to one `eqToHom`. -/
theorem aux_comp_eqToHom_trans {C : Type*} [Category C] {X Y Z W : C} (f : X ⟶ Y) (p : Y = Z)
    (q : Z = W) : (f ≫ eqToHom p) ≫ eqToHom q = f ≫ eqToHom (p.trans q) := by
  rw [Category.assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The local isomorphism of a cover context is the transported `ηR0` fibre
conjugated by the `ψ`-naturality isomorphisms.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_cover_eQ_eta_tr {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (C : AuxCoverCtx U) :
    C.eQ = ((Cat.Hom.toNatIso (U.ψ.naturality C.πQ.op.toLoc)).app C.a).symm ≪≫
      aux_eta_tr U C.φQ
        (eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ2).app
            (.mk (op C.Q))).toFunctor.obj p)
          ((aux_ptφ_def C.φQ).trans C.hptR0.symm)) ≪≫ C.rho2_to_aQ)
        (eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ1).app
            (.mk (op C.Q))).toFunctor.obj p)
          ((aux_ptφ_def C.φQ).trans C.hptR0.symm)) ≪≫ C.rho1_to_bQ) ≪≫
      (Cat.Hom.toNatIso (U.ψ.naturality C.πQ.op.toLoc)).app C.b := by
  have hpt : C.ptR0 = aux_ptφ C.φQ := C.hptR0.trans (aux_ptφ_def C.φQ).symm
  have hη : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0
        (.mk (op C.Q)))).app C.ptR0) =
      ((U.ψ.app (.mk (op C.Q))).toFunctor.mapIso (eqToIso (congrArg
        (fun p => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op C.Q))).toFunctor.obj p)
        hpt))) ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0
        (.mk (op C.Q)))).app (aux_ptφ C.φQ)) ≪≫
      ((U.ψ.app (.mk (op C.Q))).toFunctor.mapIso (eqToIso (congrArg
        (fun p => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op C.Q))).toFunctor.obj p)
        hpt))).symm := by
    have h := Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq
      (U.ηR0.hom.as.app (.mk (op C.Q))).toNatTrans hpt
    have hL : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0
          (.mk (op C.Q)))).app C.ptR0).hom =
        (U.ηR0.hom.as.app (.mk (op C.Q))).toNatTrans.app C.ptR0 := by
      simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
    have hR : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0
          (.mk (op C.Q)))).app (aux_ptφ C.φQ)).hom =
        (U.ηR0.hom.as.app (.mk (op C.Q))).toNatTrans.app (aux_ptφ C.φQ) := by
      simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Functor.mapIso_inv, CategoryTheory.eqToIso.hom,
      CategoryTheory.eqToIso.inv, CategoryTheory.eqToHom_map, hL, hR]
    exact h
  have htX : C.transX =
      ((U.ψ.app (.mk (op C.Q))).toFunctor.mapIso C.rho2_to_aQ) ≪≫
        (Cat.Hom.toNatIso (U.ψ.naturality C.πQ.op.toLoc)).app C.a := by
    rw [C.htransX]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, Category.id_comp]
  have htY : C.transY =
      ((U.ψ.app (.mk (op C.Q))).toFunctor.mapIso C.rho1_to_bQ) ≪≫
        (Cat.Hom.toNatIso (U.ψ.naturality C.πQ.op.toLoc)).app C.b := by
    rw [C.htransY]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, Category.id_comp]
  rw [C.heQ, htX, htY, aux_eta_tr_def, hη]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
    CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.inv,
    CategoryTheory.Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The composite of the whiskered `ηR0` isos over the two factors of a pullback
`P = R0 ×_{A.U} R0`, transported to the `f`-route: from the `ρ1`-composite to the
`ρ2`-composite over `S`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_eta_comp {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S P : Scheme.{u}} (f : S ⟶ U.π.U) (s : S ⟶ P)
    (fstP : P ⟶ U.π.U) (sndP : P ⟶ U.π.U)
    (eq1 : f ≫ U.ρ1 = (s ≫ sndP) ≫ U.ρ1)
    (eq2 : f ≫ U.ρ2 = (s ≫ fstP) ≫ U.ρ2)
    (eqMid : (s ≫ sndP) ≫ U.ρ2 = (s ≫ fstP) ≫ U.ρ1) :
    ((HodgeAtoms.schemeStackMap (f ≫ U.ρ1) ≫ U.ψ) :
      (schemeStack S).toSchPseudofunctor ⟶
        (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor) ≅
    ((HodgeAtoms.schemeStackMap (f ≫ U.ρ2) ≫ U.ψ) :
      (schemeStack S).toSchPseudofunctor ⟶
        (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor) :=
  @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
      (schemeStack U.A.U).toSchPseudofunctor
      (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (eqToIso (congrArg HodgeAtoms.schemeStackMap eq1)) U.ψ ≪≫
    aux_eta_ssm U (s ≫ sndP) ≪≫
    @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
      (schemeStack U.A.U).toSchPseudofunctor
      (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (eqToIso (congrArg HodgeAtoms.schemeStackMap eqMid)) U.ψ ≪≫
    aux_eta_ssm U (s ≫ fstP) ≪≫
    (@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
      (schemeStack U.A.U).toSchPseudofunctor
      (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (eqToIso (congrArg HodgeAtoms.schemeStackMap eq2)) U.ψ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The composite whiskered `ηR0` over a pullback point satisfies the lift condition
with the whiskered alphas at the composite classifying morphism.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_comp_whisker {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (f : S ⟶ U.π.U) (s : S ⟶ Limits.pullback U.ρ1 U.ρ2)
    (hφC : yoneda.map f ≫ U.π.a = yoneda.map s ≫ aux_gC U)
    (eq1 : f ≫ U.ρ1 = (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2)) ≫ U.ρ1)
    (eq2 : f ≫ U.ρ2 = (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2)) ≫ U.ρ2)
    (eqMid : (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2)) ≫ U.ρ2 = (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2)) ≫ U.ρ1) :
    Bicategory.whiskerRightIso
        (Bicategory.whiskerRightIso (aux_eta_comp U f s (Limits.pullback.fst U.ρ1 U.ρ2) (Limits.pullback.snd U.ρ1 U.ρ2) eq1 eq2 eqMid)
          (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) U.ν.nu.left ≪≫
        aux_alpha2_ssm U f = aux_alpha1_ssm U f := by
  have hηcompdef : aux_eta_comp U f s (Limits.pullback.fst U.ρ1 U.ρ2) (Limits.pullback.snd U.ρ1 U.ρ2) eq1 eq2 eqMid =
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
          (schemeStack U.A.U).toSchPseudofunctor
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
          (eqToIso (congrArg HodgeAtoms.schemeStackMap eq1)) U.ψ ≪≫
        aux_eta_ssm U (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2)) ≪≫
        @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
          (schemeStack U.A.U).toSchPseudofunctor
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
          (eqToIso (congrArg HodgeAtoms.schemeStackMap eqMid)) U.ψ ≪≫
        aux_eta_ssm U (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2)) ≪≫
        (@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
          (schemeStack U.A.U).toSchPseudofunctor
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
          (eqToIso (congrArg HodgeAtoms.schemeStackMap eq2)) U.ψ).symm := rfl
  have objEqpt_f : ((HodgeAtoms.schemeStackMap f).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) = aux_ptφ f := by
    rw [aux_ssm_obj_pt_gen f (𝟙 S), Category.id_comp]
  have objEqpt_fst : ((HodgeAtoms.schemeStackMap (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2))).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) = aux_ptφ (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2)) := by
    rw [aux_ssm_obj_pt_gen (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2)) (𝟙 S), Category.id_comp]
  have objEqpt_snd : ((HodgeAtoms.schemeStackMap (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2))).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) = aux_ptφ (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2)) := by
    rw [aux_ssm_obj_pt_gen (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2)) (𝟙 S), Category.id_comp]
  have objEqx1 : ((HodgeAtoms.schemeStackMap (f ≫ U.ρ1)).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) =
      ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2))) :=
    (aux_ssmcomp2_obj_pt f (𝟙 S) U.ρ1).trans
      ((congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj y)
        objEqpt_f).trans
        ((aux_ssm_obj_pt_gen U.ρ1 f).trans
          ((congrArg aux_ptφ eq1).trans (aux_ssm_obj_pt_gen U.ρ1 (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2))).symm)))
  have objEqx2 : ((HodgeAtoms.schemeStackMap (f ≫ U.ρ2)).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) =
      ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2))) :=
    (aux_ssmcomp2_obj_pt f (𝟙 S) U.ρ2).trans
      ((congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj y)
        objEqpt_f).trans
        ((aux_ssm_obj_pt_gen U.ρ2 f).trans
          ((congrArg aux_ptφ eq2).trans (aux_ssm_obj_pt_gen U.ρ2 (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2))).symm)))
  have objEqMidα : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2))) =
      ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2))) :=
    (aux_ssm_obj_pt_gen U.ρ2 (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2))).trans
      ((congrArg aux_ptφ eqMid).trans (aux_ssm_obj_pt_gen U.ρ1 (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2))).symm)
  have hfib_comp :
      (((aux_eta_comp U f s (Limits.pullback.fst U.ρ1 U.ρ2) (Limits.pullback.snd U.ρ1 U.ρ2)
          eq1 eq2 eqMid).hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ (𝟙 S))) =
        eqToHom (congrArg (fun t : S ⟶ U.A.U => ((U.ψ.app (.mk (op S))).toFunctor.obj
            (((HodgeAtoms.schemeStackMap t).app (.mk (op S))).toFunctor.obj (aux_ptφ (𝟙 S))))) eq1) ≫
        (((aux_eta_ssm U (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2))).hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ (𝟙 S))) ≫
        eqToHom (congrArg (fun t : S ⟶ U.A.U => ((U.ψ.app (.mk (op S))).toFunctor.obj
            (((HodgeAtoms.schemeStackMap t).app (.mk (op S))).toFunctor.obj (aux_ptφ (𝟙 S))))) eqMid) ≫
        (((aux_eta_ssm U (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2))).hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ (𝟙 S))) ≫
        eqToHom (congrArg (fun t : S ⟶ U.A.U => ((U.ψ.app (.mk (op S))).toFunctor.obj
            (((HodgeAtoms.schemeStackMap t).app (.mk (op S))).toFunctor.obj (aux_ptφ (𝟙 S))))) eq2).symm := by
    have hwh : ∀ {t₁ t₂ : S ⟶ U.A.U} (ht : t₁ = t₂),
        (((@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
            (schemeStack U.A.U).toSchPseudofunctor
            (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
            (eqToIso (congrArg HodgeAtoms.schemeStackMap ht)) U.ψ).hom.as.app
          (.mk (op S))).toNatTrans.app (aux_ptφ (𝟙 S))) =
          eqToHom (congrArg (fun t : S ⟶ U.A.U => ((U.ψ.app (.mk (op S))).toFunctor.obj
            (((HodgeAtoms.schemeStackMap t).app (.mk (op S))).toFunctor.obj (aux_ptφ (𝟙 S))))) ht) := by
      intro t₁ t₂ ht; subst ht; simp
    have hwh_inv : ∀ {t₁ t₂ : S ⟶ U.A.U} (ht : t₁ = t₂),
        (((@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
            (schemeStack U.A.U).toSchPseudofunctor
            (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
            (eqToIso (congrArg HodgeAtoms.schemeStackMap ht)) U.ψ).inv.as.app
          (.mk (op S))).toNatTrans.app (aux_ptφ (𝟙 S))) =
          eqToHom (congrArg (fun t : S ⟶ U.A.U => ((U.ψ.app (.mk (op S))).toFunctor.obj
            (((HodgeAtoms.schemeStackMap t).app (.mk (op S))).toFunctor.obj (aux_ptφ (𝟙 S))))) ht).symm := by
      intro t₁ t₂ ht; subst ht; simp
    rw [hηcompdef]
    simp only [Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app]
    rw [hwh eq1, hwh eqMid, hwh_inv eq2]
  refine aux_iso_eq_of_idpt _ _ ?_
  apply Iso.ext
  simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
    Cat.Hom₂.comp_app]
  rw [← aux_ptφ_eq (𝟙 S), hfib_comp,
    aux_eta_ssm_fibre U (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2)) (𝟙 S),
    aux_eta_ssm_fibre U (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2)) (𝟙 S),
    aux_alpha1_ssm_fibre U f (𝟙 S), aux_alpha2_ssm_fibre U f (𝟙 S),
    aux_beta_ssm_fibre U f (𝟙 S),
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.ηR0.hom.as.app (.mk (op S))).toNatTrans objEqpt_snd,
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.ηR0.hom.as.app (.mk (op S))).toNatTrans objEqpt_fst,
    aux_beta_nat_gen U f objEqpt_f,
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.αU.hom.as.app (.mk (op S))).toNatTrans objEqx1,
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.αU.hom.as.app (.mk (op S))).toNatTrans objEqx2,
    aux_alphaU_eta_beta U (s ≫ (Limits.pullback.snd U.ρ1 U.ρ2)),
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.αU.hom.as.app (.mk (op S))).toNatTrans objEqMidα,
    aux_alphaU_eta_beta U (s ≫ (Limits.pullback.fst U.ρ1 U.ρ2)),
    ← aux_beta_comp_fibre U s f hφC eq2 eq1 eqMid.symm]
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map, eqToHom_trans,
    Category.assoc, Category.comp_id]
  simp only [← Category.assoc, aux_comp_eqToHom_trans, Category.id_comp, Category.comp_id]
  have hchain5 : ∀ (C : Cat.{u, u + 1}) {A0 A0' A1 A1' A2 A2' A3' A4' A5 A5' A6 : C}
      {p0a : A0 = A0'} {p0b : A0' = A1} {q0 : A0 = A1}
      (f1 : A1 ⟶ A1') {p1 q1 : A1' = A2}
      (f2 : A2 ⟶ A2') {p2 : A2' = A2'}
      (f3 : A2' ⟶ A3') {p3 : A3' = A3'}
      (f4 : A3' ⟶ A4') {p4 q4 : A4' = A5}
      (f5 : A5 ⟶ A5') {p5 q5 : A5' = A6},
      ((((((((((eqToHom p0a ≫ eqToHom p0b) ≫ f1) ≫ eqToHom p1) ≫ f2) ≫ eqToHom p2) ≫ f3) ≫ eqToHom p3) ≫ f4) ≫ eqToHom p4) ≫ f5) ≫ eqToHom p5 =
      (((((((eqToHom q0 ≫ f1) ≫ eqToHom q1) ≫ f2) ≫ f3) ≫ f4) ≫ eqToHom q4) ≫ f5) ≫ eqToHom q5 := by
    intro C A0 A0' A1 A1' A2 A2' A3' A4' A5 A5' A6 p0a p0b q0 f1 p1 q1 f2 p2 f3 p3 f4 p4 q4 f5 p5 q5
    simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact hchain5 ((U.W.W.toStackOver U.Y).X.toSchPseudofunctor.obj (.mk (op S))) _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of the whiskered `ηR0` iso at a classifying point, in iso form.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_ssm_fibre_at {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S X : Scheme.{u}} (ρ : S ⟶ U.π.U) (χ : X ⟶ S) :
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (aux_eta_ssm U ρ)
        (.mk (op X)))).app (aux_ptφ χ) =
      ((U.ψ.app (.mk (op X))).toFunctor.mapIso (eqToIso
        (aux_ssmcomp2_obj_pt ρ χ U.ρ1))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op X)))).app
          (((HodgeAtoms.schemeStackMap ρ).app (.mk (op X))).toFunctor.obj (aux_ptφ χ)) ≪≫
        ((U.ψ.app (.mk (op X))).toFunctor.mapIso (eqToIso
          (aux_ssmcomp2_obj_pt ρ χ U.ρ2).symm)) := by
  apply Iso.ext
  simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_map,
    aux_eta_ssm_fibre]

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of the whiskered `ηR0` iso at a classifying point, transported to the
`ηR0` fibre at the target point, in merged form.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_ssm_fibre_at' {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S X : Scheme.{u}} (ρ : S ⟶ U.π.U) (χ : X ⟶ S) {φ : X ⟶ U.π.U}
    (objEq : ((HodgeAtoms.schemeStackMap ρ).app (.mk (op X))).toFunctor.obj
        (aux_ptφ χ) = aux_ptφ φ) :
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (aux_eta_ssm U ρ)
        (.mk (op X)))).app (aux_ptφ χ) =
      ((U.ψ.app (.mk (op X))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt ρ χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op X))).toFunctor.obj y)
            objEq)))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op X)))).app
          (aux_ptφ φ) ≪≫
        ((((U.ψ.app (.mk (op X))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op X))).toFunctor.obj y)
            objEq))))).symm ≪≫
          ((U.ψ.app (.mk (op X))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt ρ χ U.ρ2).symm)) := by
  rw [aux_eta_ssm_fibre_at U ρ χ, aux_etaR0_nat U ρ χ objEq]
  simp only [← Iso.trans_assoc, ← CategoryTheory.Functor.mapIso_trans, eqToIso_trans]

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of the composite whiskered `ηR0` iso at a classifying point: the composite
of the transported `ηR0` fibres at the two factors, conjugated by the eqToIso
transports of the `ρ`-matchings.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_comp_fibre {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S P Q : Scheme.{u}} (f : S ⟶ U.π.U) (s : S ⟶ P)
    (fstP : P ⟶ U.π.U) (sndP : P ⟶ U.π.U)
    (eq1 : f ≫ U.ρ1 = (s ≫ sndP) ≫ U.ρ1)
    (eq2 : f ≫ U.ρ2 = (s ≫ fstP) ≫ U.ρ2)
    (eqMid : (s ≫ sndP) ≫ U.ρ2 = (s ≫ fstP) ≫ U.ρ1)
    (χ : Q ⟶ S) {φ₁ φ₂ : Q ⟶ U.π.U}
    (objEqχfst : ((HodgeAtoms.schemeStackMap (s ≫ fstP)).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ χ) = aux_ptφ φ₁)
    (objEqχsnd : ((HodgeAtoms.schemeStackMap (s ≫ sndP)).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ χ) = aux_ptφ φ₂) :
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (aux_eta_comp U f s fstP sndP eq1 eq2 eqMid) (.mk (op Q)))).app (aux_ptφ χ) =
      (eqToIso (congrArg (fun F : (schemeStack S).toSchPseudofunctor ⟶
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor =>
        (F.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ))
        (congrArg (fun t : S ⟶ U.A.U => (HodgeAtoms.schemeStackMap t ≫ U.ψ : (schemeStack S).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor)) eq1))) ≪≫
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt (s ≫ sndP) χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y)
            objEqχsnd)))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ₂) ≪≫
        ((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y)
            objEqχsnd))))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt (s ≫ sndP) χ U.ρ2).symm))) ≪≫
      (eqToIso (congrArg (fun F : (schemeStack S).toSchPseudofunctor ⟶
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor =>
        (F.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ))
        (congrArg (fun t : S ⟶ U.A.U => (HodgeAtoms.schemeStackMap t ≫ U.ψ : (schemeStack S).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor)) eqMid))) ≪≫
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt (s ≫ fstP) χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y)
            objEqχfst)))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ₁) ≪≫
        ((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y)
            objEqχfst))))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt (s ≫ fstP) χ U.ρ2).symm))) ≪≫
      (eqToIso (congrArg (fun F : (schemeStack S).toSchPseudofunctor ⟶
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor =>
        (F.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ))
        (congrArg (fun t : S ⟶ U.A.U => (HodgeAtoms.schemeStackMap t ≫ U.ψ : (schemeStack S).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor)) eq2))).symm := by
  have stepSnd := aux_eta_ssm_fibre_at' U (s ≫ sndP) χ objEqχsnd
  have stepFst := aux_eta_ssm_fibre_at' U (s ≫ fstP) χ objEqχfst
  have hcompdef : aux_eta_comp U f s fstP sndP eq1 eq2 eqMid =
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
          (schemeStack U.A.U).toSchPseudofunctor
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
          (eqToIso (congrArg HodgeAtoms.schemeStackMap eq1)) U.ψ ≪≫
        aux_eta_ssm U (s ≫ sndP) ≪≫
        @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
          (schemeStack U.A.U).toSchPseudofunctor
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
          (eqToIso (congrArg HodgeAtoms.schemeStackMap eqMid)) U.ψ ≪≫
        aux_eta_ssm U (s ≫ fstP) ≪≫
        (@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
          (schemeStack U.A.U).toSchPseudofunctor
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
          (eqToIso (congrArg HodgeAtoms.schemeStackMap eq2)) U.ψ).symm := rfl
  have happ_trans : ∀ {P₀ P : SchPseudofunctor.{u}} {F₁ F₂ F₃ : P₀ ⟶ P}
      (e₁ : F₁ ≅ F₂) (e₂ : F₂ ≅ F₃) (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P₀.obj b),
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (e₁ ≪≫ e₂) b)).app x =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ b)).app x ≪≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ b)).app x := by
    intro _ _ _ _ _ e₁ e₂ b x
    apply Iso.ext
    simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app]
  have happ_symm : ∀ {P₀ P : SchPseudofunctor.{u}} {F₁ F₂ : P₀ ⟶ P}
      (e : F₁ ≅ F₂) (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P₀.obj b),
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.symm b)).app x =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)).app x).symm := by
    intro _ _ _ _ e b x
    apply Iso.ext
    simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv,
      Iso.symm_hom]
  have hwhisk : ∀ {t₁ t₂ : S ⟶ U.A.U} (ht : t₁ = t₂),
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor
          (schemeStack U.A.U).toSchPseudofunctor
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
          (eqToIso (congrArg HodgeAtoms.schemeStackMap ht)) U.ψ) (.mk (op Q)))).app (aux_ptφ χ) =
        eqToIso (congrArg (fun F : (schemeStack S).toSchPseudofunctor ⟶
            (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor =>
          (F.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ))
          (congrArg (fun t : S ⟶ U.A.U => (HodgeAtoms.schemeStackMap t ≫ U.ψ :
            (schemeStack S).toSchPseudofunctor ⟶
              (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor)) ht)) := by
    intro t₁ t₂ ht; subst ht; exact Iso.ext (by simp)
  rw [hcompdef, happ_trans, happ_trans, happ_trans, happ_trans, happ_symm,
    hwhisk eq1, hwhisk eqMid, hwhisk eq2, stepSnd, stepFst]

set_option backward.isDefEq.respectTransparency false in
/-- Multiplicativity of transported `ηR0` fibres on composable triples, by
uniqueness of lifts over the triple scheme `hr.pullback aux_gC` (étale over the
pullback of `ρ1` and `ρ2`, with `ρ`-matchings from the presentation square and
iso-composition from the composite classifying map).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_tr_multiplicative_aux {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (huniq : ∀ {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
      [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
      (ν : normalizationDatum X W)
      (S : Scheme.{u}) [IsNormalScheme S] [IsLocallyNoetherian S]
      (qM : (schemeStack S).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (hgen : ∀ η : genericPoints S,
        StackPoints.ofScheme qM η.val ∈
          Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
            ν.birationalOpenMap.left)))
      (Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶
        (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
      (α₁ : (Φ₁ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM)
      (α₂ : (Φ₂ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM),
      ∃! η : Φ₁ ≅ Φ₂,
        Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ν.nu.left ≪≫
          α₂ = α₁)
    {Q : Scheme.{u}} (φ₁ φ₂ φ₁₂ : Q ⟶ U.π.U)
    (hb : φ₁ ≫ U.ρ1 = φ₂ ≫ U.ρ2) (ha : φ₁₂ ≫ U.ρ2 = φ₁ ≫ U.ρ2)
    (hc : φ₁₂ ≫ U.ρ1 = φ₂ ≫ U.ρ1)
    (hiso : yoneda.map φ₁₂ ≫ U.π.a =
      yoneda.map (Limits.pullback.lift φ₁ φ₂ hb) ≫ aux_gC U)
    {aQ bQ cQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsA₁ : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁) ≅ aQ)
    (clsB₁ : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁) ≅ bQ)
    (clsA₂ : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₂) ≅ bQ)
    (clsB₂ : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₂) ≅ cQ)
    (clsA₁₂ : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁₂) ≅ aQ)
    (clsB₁₂ : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁₂) ≅ cQ) :
    aux_eta_tr U φ₁₂ clsA₁₂ clsB₁₂ =
      aux_eta_tr U φ₁ clsA₁ clsB₁ ≪≫ aux_eta_tr U φ₂ clsA₂ clsB₂ := by
  classical
  let hr := U.π.isEtaleAtlas.relativelyRepresentable
  let P3 : Scheme.{u} := Limits.pullback U.ρ1 U.ρ2
  let fstP : P3 ⟶ U.π.U := Limits.pullback.fst U.ρ1 U.ρ2
  let sndP : P3 ⟶ U.π.U := Limits.pullback.snd U.ρ1 U.ρ2
  let ξ : Q ⟶ P3 := Limits.pullback.lift φ₁ φ₂ hb
  have hξfst : ξ ≫ fstP = φ₁ := Limits.pullback.lift_fst φ₁ φ₂ hb
  have hξsnd : ξ ≫ sndP = φ₂ := Limits.pullback.lift_snd φ₁ φ₂ hb
  let C3 : Scheme.{u} := hr.pullback (aux_gC U)
  let f3 : C3 ⟶ U.π.U := hr.fst' (aux_gC U)
  let s3 : C3 ⟶ P3 := hr.snd (aux_gC U)
  have hw3 : yoneda.map f3 ≫ U.π.a = yoneda.map s3 ≫ aux_gC U := by
    rw [hr.map_fst' (aux_gC U)]
    exact hr.w (aux_gC U)
  haveI : Etale s3 := U.π.isEtaleAtlas.etale_snd (aux_gC U)
  haveI : Smooth U.ρ1 := U.hρ1sm
  haveI : Smooth sndP := inferInstance
  have eq1 : f3 ≫ U.ρ1 = (s3 ≫ sndP) ≫ U.ρ1 := by
    apply yoneda.map_injective
    have h1 : yoneda.map (f3 ≫ U.ρ1) = yoneda.map s3 ≫ aux_gC U ≫ U.R.toBase := by
      simp only [Functor.map_comp, U.hρ1map, ← Category.assoc, hw3]
    rw [h1, aux_gC_toBase U s3]
    congr 1
  have eq2 : f3 ≫ U.ρ2 = (s3 ≫ fstP) ≫ U.ρ2 := by
    apply yoneda.map_injective
    have h1 : yoneda.map (f3 ≫ U.ρ2) = yoneda.map s3 ≫ aux_gC U ≫ U.R.toSource := by
      simp only [Functor.map_comp, U.hρ2map, ← Category.assoc, hw3]
    rw [h1, aux_gC_toSource U s3]
    congr 1
  have eqMid : (s3 ≫ sndP) ≫ U.ρ2 = (s3 ≫ fstP) ≫ U.ρ1 := by
    show (s3 ≫ Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.ρ2 =
      (s3 ≫ Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.ρ1
    simp only [Category.assoc]
    rw [← Limits.pullback.condition]
  have hnormP3 : IsNormalScheme P3 := by
    haveI : IsNormalScheme U.π.U := U.hR0norm
    haveI : Stacks.AlgebraicGeometry.IsNormal U.π.U :=
      ⟨fun y => inferInstance, fun y => inferInstance⟩
    have hX : Stacks.AlgebraicGeometry.IsNormal P3 := Stacks.AlgebraicGeometry.isNormal_of_smooth sndP
    exact ⟨fun x => hX.stalk_isDomain x, fun x => hX.stalk_normal x⟩
  have hnormC3 : IsNormalScheme C3 := by
    haveI : IsNormalScheme P3 := hnormP3
    haveI : Stacks.AlgebraicGeometry.IsNormal P3 :=
      ⟨fun y => inferInstance, fun y => inferInstance⟩
    haveI : Smooth s3 := inferInstance
    have hX : Stacks.AlgebraicGeometry.IsNormal C3 := Stacks.AlgebraicGeometry.isNormal_of_smooth s3
    exact ⟨fun x => hX.stalk_isDomain x, fun x => hX.stalk_normal x⟩
  have hlocP3 : IsLocallyNoetherian P3 := by
    haveI : IsLocallyNoetherian U.π.U := U.hR0loc
    exact LocallyOfFiniteType.isLocallyNoetherian sndP
  have hlocC3 : IsLocallyNoetherian C3 := by
    haveI : IsLocallyNoetherian P3 := hlocP3
    exact LocallyOfFiniteType.isLocallyNoetherian s3
  haveI : IsNormalScheme C3 := hnormC3
  haveI : IsLocallyNoetherian C3 := hlocC3
  have hgenC3 : ∀ η : genericPoints C3,
      StackPoints.ofScheme
          (HodgeAtoms.schemeStackMap (f3 ≫ U.ρ1) ≫ U.A.map ≫ U.N.nu.left ≫ U.fZ.left) η.val ∈
        Set.range (Classical.choose (points_map_continuous (Y := U.W.W.toStack)
          U.ν.birationalOpenMap.left)) := by
    intro η
    have hg1 : s3 η.val ∈ genericPoints P3 :=
      Stacks.AlgebraicGeometry.genericPoints_map_of_generalizingMap (⇑s3)
        (AlgebraicGeometry.Flat.generalizingMap s3) η.property
    have hg2 : sndP (s3 η.val) ∈ genericPoints U.π.U :=
      Stacks.AlgebraicGeometry.genericPoints_map_of_generalizingMap (⇑sndP)
        (AlgebraicGeometry.Flat.generalizingMap sndP) hg1
    have hg3 : U.ρ1 (sndP (s3 η.val)) ∈ genericPoints U.A.U :=
      Stacks.AlgebraicGeometry.genericPoints_map_of_generalizingMap (⇑U.ρ1)
        (AlgebraicGeometry.Flat.generalizingMap U.ρ1) hg2
    have hpt : StackPoints.ofScheme
          (HodgeAtoms.schemeStackMap (f3 ≫ U.ρ1) ≫ U.A.map ≫ U.N.nu.left ≫ U.fZ.left) η.val =
        StackPoints.ofScheme (U.A.map ≫ U.N.nu.left ≫ U.fZ.left) ((f3 ≫ U.ρ1) η.val) := by
      have hcomp : HodgeAtoms.schemeStackMap (f3 ≫ U.ρ1) ≫
            (U.A.map ≫ U.N.nu.left ≫ U.fZ.left) =
          (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (f3 ≫ U.ρ1))).vcomp
            (U.A.map ≫ U.N.nu.left ≫ U.fZ.left) := by
        rw [HodgeAtoms.schemeStackMap_def (f3 ≫ U.ρ1)]
        rfl
      rw [hcomp]
      exact StackPoints.ofScheme_precomp _ _ _
    rw [hpt, eq1]
    exact U.hgen ⟨U.ρ1 (sndP (s3 η.val)), hg3⟩
  have hcompWhisk : Bicategory.whiskerRightIso
        (Bicategory.whiskerRightIso (aux_eta_comp U f3 s3 fstP sndP eq1 eq2 eqMid)
          (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) U.ν.nu.left ≪≫
        aux_alpha2_ssm U f3 = aux_alpha1_ssm U f3 :=
    aux_eta_comp_whisker U f3 s3 hw3 eq1 eq2 eqMid
  have ηeq : aux_eta_ssm U f3 = aux_eta_comp U f3 s3 fstP sndP eq1 eq2 eqMid :=
    (huniq U.ν C3 (HodgeAtoms.schemeStackMap (f3 ≫ U.ρ1) ≫ U.A.map ≫ U.N.nu.left ≫
      U.fZ.left) hgenC3 _ _ (aux_alpha1_ssm U f3) (aux_alpha2_ssm U f3)).unique
      (aux_eta_ssm_whisker U f3) hcompWhisk
  let χ : Q ⟶ C3 := hr.lift' φ₁₂ ξ hiso
  have hχf3 : χ ≫ f3 = φ₁₂ := hr.lift'_fst φ₁₂ ξ hiso
  have hχs3 : χ ≫ s3 = ξ := hr.lift'_snd φ₁₂ ξ hiso
  have objEqχf3 : ((HodgeAtoms.schemeStackMap f3).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ χ) = aux_ptφ φ₁₂ := by
    rw [aux_ssm_obj_pt_gen f3 χ, hχf3]
  have objEqχfst : ((HodgeAtoms.schemeStackMap (s3 ≫ fstP)).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ χ) = aux_ptφ φ₁ := by
    rw [aux_ssm_obj_pt_gen (s3 ≫ fstP) χ, ← Category.assoc, hχs3, hξfst]
  have objEqχsnd : ((HodgeAtoms.schemeStackMap (s3 ≫ sndP)).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ χ) = aux_ptφ φ₂ := by
    rw [aux_ssm_obj_pt_gen (s3 ≫ sndP) χ, ← Category.assoc, hχs3, hξsnd]
  have hfib : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (aux_eta_ssm U f3)
        (.mk (op Q)))).app (aux_ptφ χ) =
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (aux_eta_comp U f3 s3 fstP sndP eq1 eq2 eqMid) (.mk (op Q)))).app (aux_ptφ χ) :=
    congrArg (fun η => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η
      (.mk (op Q)))).app (aux_ptφ χ)) ηeq
  have hηC : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (aux_eta_ssm U f3)
        (.mk (op Q)))).app (aux_ptφ χ) =
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt f3 χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y)
            objEqχf3)))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ₁₂) ≪≫
        ((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y)
            objEqχf3))))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt f3 χ U.ρ2).symm)) := by
    rw [aux_eta_ssm_fibre_at U f3 χ, aux_etaR0_nat U f3 χ objEqχf3]
    simp only [← Iso.trans_assoc, ← CategoryTheory.Functor.mapIso_trans, eqToIso_trans]
  have hηcomp : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (aux_eta_comp U f3 s3 fstP sndP eq1 eq2 eqMid) (.mk (op Q)))).app (aux_ptφ χ) =
      (eqToIso (congrArg (fun F : (schemeStack C3).toSchPseudofunctor ⟶
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor =>
        (F.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ))
        (congrArg (fun t : C3 ⟶ U.A.U => (HodgeAtoms.schemeStackMap t ≫ U.ψ : (schemeStack C3).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor)) eq1))) ≪≫
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt (s3 ≫ sndP) χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y)
            objEqχsnd)))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ₂) ≪≫
        ((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y)
            objEqχsnd))))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt (s3 ≫ sndP) χ U.ρ2).symm))) ≪≫
      (eqToIso (congrArg (fun F : (schemeStack C3).toSchPseudofunctor ⟶
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor =>
        (F.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ))
        (congrArg (fun t : C3 ⟶ U.A.U => (HodgeAtoms.schemeStackMap t ≫ U.ψ : (schemeStack C3).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor)) eqMid))) ≪≫
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt (s3 ≫ fstP) χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y)
            objEqχfst)))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ₁) ≪≫
        ((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y)
            objEqχfst))))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt (s3 ≫ fstP) χ U.ρ2).symm))) ≪≫
      (eqToIso (congrArg (fun F : (schemeStack C3).toSchPseudofunctor ⟶
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor =>
        (F.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ))
        (congrArg (fun t : C3 ⟶ U.A.U => (HodgeAtoms.schemeStackMap t ≫ U.ψ : (schemeStack C3).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor)) eq2))).symm :=
    aux_eta_comp_fibre U f3 s3 fstP sndP eq1 eq2 eqMid χ objEqχfst objEqχsnd
  have hη12 : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
        (aux_ptφ φ₁₂) =
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt f3 χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y)
            objEqχf3))))).symm ≪≫
      (eqToIso (congrArg (fun F : (schemeStack C3).toSchPseudofunctor ⟶
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor =>
        (F.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ))
        (congrArg (fun t : C3 ⟶ U.A.U => (HodgeAtoms.schemeStackMap t ≫ U.ψ : (schemeStack C3).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor)) eq1))) ≪≫
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt (s3 ≫ sndP) χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y)
            objEqχsnd)))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ₂) ≪≫
        ((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y)
            objEqχsnd))))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt (s3 ≫ sndP) χ U.ρ2).symm))) ≪≫
      (eqToIso (congrArg (fun F : (schemeStack C3).toSchPseudofunctor ⟶
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor =>
        (F.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ))
        (congrArg (fun t : C3 ⟶ U.A.U => (HodgeAtoms.schemeStackMap t ≫ U.ψ : (schemeStack C3).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor)) eqMid))) ≪≫
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt (s3 ≫ fstP) χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y)
            objEqχfst)))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ₁) ≪≫
        ((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y)
            objEqχfst))))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt (s3 ≫ fstP) χ U.ρ2).symm))) ≪≫
      (eqToIso (congrArg (fun F : (schemeStack C3).toSchPseudofunctor ⟶
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor =>
        (F.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ))
        (congrArg (fun t : C3 ⟶ U.A.U => (HodgeAtoms.schemeStackMap t ≫ U.ψ : (schemeStack C3).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor)) eq2))).symm ≪≫
      (((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y)
            objEqχf3))))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt f3 χ U.ρ2).symm))).symm := by
    have htmp : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ₁₂) =
        (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
          ((aux_ssmcomp2_obj_pt f3 χ U.ρ1).trans (congrArg
            (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y)
              objEqχf3))))).symm ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (aux_eta_ssm U f3)
          (.mk (op Q)))).app (aux_ptφ χ) ≪≫
        (((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y)
            objEqχf3))))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt f3 χ U.ρ2).symm))).symm := by
      rw [hηC]
      simp
    rw [htmp, hfib, hηcomp]
    simp only [Iso.trans_assoc]
  haveI : CategoryTheory.IsDiscrete ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have objEqρ2 : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁₂) =
      ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ₁) :=
    (aux_ssm_obj_pt_gen U.ρ2 φ₁₂).trans
      ((congrArg aux_ptφ ha).trans (aux_ssm_obj_pt_gen U.ρ2 φ₁).symm)
  have objEqρ1 : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁₂) =
      ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ₂) :=
    (aux_ssm_obj_pt_gen U.ρ1 φ₁₂).trans
      ((congrArg aux_ptφ hc).trans (aux_ssm_obj_pt_gen U.ρ1 φ₂).symm)
  have objEqρMid : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁) =
      ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ₂) :=
    (aux_ssm_obj_pt_gen U.ρ1 φ₁).trans
      ((congrArg aux_ptφ hb).trans (aux_ssm_obj_pt_gen U.ρ2 φ₂).symm)
  have hclsAinv : clsA₁₂.inv = clsA₁.inv ≫ eqToHom objEqρ2.symm := Subsingleton.elim _ _
  have hclsBhom : clsB₁₂.hom = eqToHom objEqρ1 ≫ clsB₂.hom := Subsingleton.elim _ _
  have hclsMidinv : clsA₂.inv = clsB₁.inv ≫ eqToHom objEqρMid := Subsingleton.elim _ _
  simp only [aux_eta_tr_def]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_inv, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.map_comp, ← Category.assoc]
  have hh := congrArg Iso.inv hη12
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_hom, eqToIso.inv,
    CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_inv, CategoryTheory.eqToIso.hom, eqToHom_trans,
    CategoryTheory.eqToHom_map, Category.assoc] at hh
  rw [hh, hclsAinv, hclsBhom, hclsMidinv]
  simp [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map, eqToHom_trans,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the local isomorphism `C.eQ` of a cover context along a morphism
`pr : R ⟶ C.Q` with `pr ≫ C.πQ = q` yields the transported `ηR0` fibre at `pr ≫ C.φQ`
conjugated by the `ψ`-naturality isomorphisms along `q`, via the `mapComp'` comparisons
of the target stack.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_cover_eQ_pullback {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (C : AuxCoverCtx U) {R : Scheme.{u}} (pr : R ⟶ C.Q) (q : R ⟶ C.T)
    (hq : pr ≫ C.πQ = q) :
    let F := (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
    let FA := (schemeStack U.A.U).toSchPseudofunctor
    ∃ (clsA : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op R))).toFunctor.obj
          (aux_ptφ (pr ≫ C.φQ)) ≅ (FA.map q.op.toLoc).toFunctor.obj C.a)
      (clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op R))).toFunctor.obj
          (aux_ptφ (pr ≫ C.φQ)) ≅ (FA.map q.op.toLoc).toFunctor.obj C.b),
      ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hq]))).app
          ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.a)) ≪≫
        ((F.map pr.op.toLoc).toFunctor.mapIso C.eQ) ≪≫
        ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hq]))).app
          ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.b)).symm =
      ((Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app C.a).symm ≪≫
        aux_eta_tr U (pr ≫ C.φQ) clsA clsB ≪≫
        (Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app C.b := by
  classical
  intro F FA
  have hcomp : C.πQ.op.toLoc ≫ pr.op.toLoc = q.op.toLoc := by
    rw [← Quiver.Hom.comp_toLoc, ← op_comp, hq]
  let clsA0 : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op C.Q))).toFunctor.obj
        (aux_ptφ C.φQ) ≅ (FA.map C.πQ.op.toLoc).toFunctor.obj C.a :=
    eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ2).app
        (.mk (op C.Q))).toFunctor.obj p)
      ((aux_ptφ_def C.φQ).trans C.hptR0.symm)) ≪≫ C.rho2_to_aQ
  let clsB0 : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op C.Q))).toFunctor.obj
        (aux_ptφ C.φQ) ≅ (FA.map C.πQ.op.toLoc).toFunctor.obj C.b :=
    eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ1).app
        (.mk (op C.Q))).toFunctor.obj p)
      ((aux_ptφ_def C.φQ).trans C.hptR0.symm)) ≪≫ C.rho1_to_bQ
  obtain ⟨clsA1, clsB1, hpb⟩ := aux_eta_pullback U pr C.φQ clsA0 clsB0
  let mcA : ∀ x : FA.obj (.mk (op C.T)),
      (FA.map q.op.toLoc).toFunctor.obj x ≅
        (FA.map pr.op.toLoc).toFunctor.obj ((FA.map C.πQ.op.toLoc).toFunctor.obj x) :=
    fun x => (Cat.Hom.toNatIso (FA.mapComp' C.πQ.op.toLoc pr.op.toLoc q.op.toLoc hcomp)).app x
  let mcF : ∀ y : F.obj (.mk (op C.T)),
      (F.map q.op.toLoc).toFunctor.obj y ≅
        (F.map pr.op.toLoc).toFunctor.obj ((F.map C.πQ.op.toLoc).toFunctor.obj y) :=
    fun y => (Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr.op.toLoc q.op.toLoc hcomp)).app y
  refine ⟨clsA1 ≪≫ (mcA C.a).symm, clsB1 ≪≫ (mcA C.b).symm, ?_⟩
  have hcomp_L : ∀ x : FA.obj (.mk (op C.T)),
      (mcF ((U.ψ.app (.mk (op C.T))).toFunctor.obj x)).hom ≫
          (F.map pr.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (U.ψ.naturality C.πQ.op.toLoc)).app x).inv) =
        (((Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app x).inv) ≫
          (U.ψ.app (.mk (op R))).toFunctor.map (mcA x).hom ≫
          (((Cat.Hom.toNatIso (U.ψ.naturality pr.op.toLoc)).app
            ((FA.map C.πQ.op.toLoc).toFunctor.obj x)).hom) := by
    intro x
    have hinv := Pseudofunctor.StrongTrans.naturality_comp'_inv_app U.ψ
      C.πQ.op.toLoc pr.op.toLoc q.op.toLoc hcomp x
    simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, mcA, mcF, FA, F]
    rw [hinv]
    simp only [Category.assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
      CategoryTheory.Functor.map_id, Category.id_comp, Cat.Hom.inv_hom_id_toNatTrans_app,
      Category.comp_id]
  have hcomp_R : ∀ x : FA.obj (.mk (op C.T)),
      (F.map pr.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (U.ψ.naturality C.πQ.op.toLoc)).app x).hom) ≫
          (mcF ((U.ψ.app (.mk (op C.T))).toFunctor.obj x)).inv =
        (((Cat.Hom.toNatIso (U.ψ.naturality pr.op.toLoc)).app
            ((FA.map C.πQ.op.toLoc).toFunctor.obj x)).inv) ≫
          (U.ψ.app (.mk (op R))).toFunctor.map (mcA x).inv ≫
          (((Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app x).hom) := by
    intro x
    have hhom := Pseudofunctor.StrongTrans.naturality_comp'_hom_app U.ψ
      C.πQ.op.toLoc pr.op.toLoc q.op.toLoc hcomp x
    simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, mcA, mcF, FA, F]
    rw [hhom, ← CategoryTheory.Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
      CategoryTheory.Functor.map_id, Category.id_comp, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
  have hpb_hom := congrArg Iso.hom hpb
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom] at hpb_hom
  rw [aux_cover_eQ_eta_tr U C]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% (hcomp_L C.a), reassoc_of% hpb_hom, hcomp_R C.b]
  simp only [aux_eta_tr_def, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
    CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Overlap compatibility of the local isomorphism `eQ` of a cover context: its two
pullbacks to the self-overlap of the étale cover agree under the descent-data
comparisons, by independence of the transported `ηR0` fibre (`aux_eta_indep`) — the
two classifying compositions over the overlap have the same image in `R.space`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_cover_hcompat_aux {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (huniq : ∀ {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
      [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
      (ν : normalizationDatum X W)
      (S : Scheme.{u}) [IsNormalScheme S] [IsLocallyNoetherian S]
      (qM : (schemeStack S).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (hgen : ∀ η : genericPoints S,
        StackPoints.ofScheme qM η.val ∈
          Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
            ν.birationalOpenMap.left)))
      (Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶
        (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
      (α₁ : (Φ₁ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM)
      (α₂ : (Φ₂ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM),
      ∃! η : Φ₁ ≅ Φ₂,
        Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ν.nu.left ≪≫
          α₂ = α₁)
    (C : AuxCoverCtx U) :
    let fam := fun _ : PUnit.{u + 1} => C.πQ
    let Dx := ((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.toDescentData
      fam).obj ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.a)
    let Dy := ((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.toDescentData
      fam).obj ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.b)
    let cmpX := Dx.iso (Limits.pullback.fst C.πQ C.πQ ≫ C.πQ) (i₁ := ⟨⟩) (i₂ := ⟨⟩)
      (Limits.pullback.fst C.πQ C.πQ) (Limits.pullback.snd C.πQ C.πQ) rfl C.hcond.symm
    let cmpY := Dy.iso (Limits.pullback.fst C.πQ C.πQ ≫ C.πQ) (i₁ := ⟨⟩) (i₂ := ⟨⟩)
      (Limits.pullback.fst C.πQ C.πQ) (Limits.pullback.snd C.πQ C.πQ) rfl C.hcond.symm
    (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
        (Limits.pullback.fst C.πQ C.πQ).op.toLoc).toFunctor.mapIso C.eQ ≪≫ cmpY =
      cmpX ≪≫ ((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
        (Limits.pullback.snd C.πQ C.πQ).op.toLoc).toFunctor.mapIso C.eQ) := by
  classical
  intro fam Dx Dy cmpX cmpY
  let F := (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
  let pr₁ := Limits.pullback.fst C.πQ C.πQ
  let pr₂ := Limits.pullback.snd C.πQ C.πQ
  let q := pr₁ ≫ C.πQ
  obtain ⟨clsA1, clsB1, h1⟩ := aux_cover_eQ_pullback U C pr₁ q rfl
  obtain ⟨clsA2, clsB2, h2⟩ := aux_cover_eQ_pullback U C pr₂ q C.hcond.symm
  have hπa : yoneda.map (pr₁ ≫ C.φQ) ≫ U.π.a = yoneda.map (pr₂ ≫ C.φQ) ≫ U.π.a := by
    simp only [yoneda.map_comp, Category.assoc, C.hwa]
    rw [← Category.assoc, ← yoneda.map_comp, C.hcond, yoneda.map_comp, Category.assoc]
  have hindep : aux_eta_tr U (pr₁ ≫ C.φQ) clsA1 clsB1 = aux_eta_tr U (pr₂ ≫ C.φQ) clsA2 clsB2 :=
    aux_eta_indep U huniq (pr₁ ≫ C.φQ) (pr₂ ≫ C.φQ) hπa clsA1 clsB1 clsA2 clsB2
  have heq :
      ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr₁.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]))).app
          ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.a)) ≪≫
        ((F.map pr₁.op.toLoc).toFunctor.mapIso C.eQ) ≪≫
        ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr₁.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]))).app
          ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.b)).symm =
      ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr₂.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, C.hcond.symm]))).app
          ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.a)) ≪≫
        ((F.map pr₂.op.toLoc).toFunctor.mapIso C.eQ) ≪≫
        ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr₂.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, C.hcond.symm]))).app
          ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.b)).symm := by
    rw [h1, h2, hindep]
  have hcmpX : cmpX =
      ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr₁.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]))).app
          ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.a)).symm ≪≫
      ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr₂.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, C.hcond.symm]))).app
          ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.a)) := by
    apply Iso.ext
    simp only [cmpX, Dx, Pseudofunctor.DescentData.iso_hom, Pseudofunctor.toDescentData_obj,
      Pseudofunctor.DescentData.ofObj_hom, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
    rfl
  have hcmpY : cmpY =
      ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr₁.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]))).app
          ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.b)).symm ≪≫
      ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr₂.op.toLoc q.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, C.hcond.symm]))).app
          ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.b)) := by
    apply Iso.ext
    simp only [cmpY, Dy, Pseudofunctor.DescentData.iso_hom, Pseudofunctor.toDescentData_obj,
      Pseudofunctor.DescentData.ofObj_hom, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
    rfl
  rw [hcmpX, hcmpY]
  have h := congrArg (fun e =>
    ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr₁.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]))).app
        ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.a)).symm ≪≫
    e ≪≫
    ((Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc pr₂.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, C.hcond.symm]))).app
        ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.b))) heq
  apply Iso.ext
  have h' := congrArg Iso.hom h
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id, Category.comp_id, Category.id_comp] using h'


end HodgeAtoms.Stack
