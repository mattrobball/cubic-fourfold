module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta_of_unique_aux
import StacksFrontier.AlgebraicGeometry.Stacks.LimitPreservingCanonicalCellStage

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The point of the stack of `S` over `Q` classified by `χ` is the `objEquiv` inverse.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_ptφ_eq {S Q : Scheme.{u}} (χ : Q ⟶ S) :
    aux_ptφ χ =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op Q)).symm χ := by
  simp only [aux_ptφ_def]
  simpa using (schemeStackMap_app_obj_point χ (ψ := 𝟙 Q) (b := op Q)).trans
    (by rw [Category.id_comp])

/-- The `(ρ ≫ ρi)`-image of the `ξ`-point is the `ρi`-image of the `(ξ ≫ ρ)`-point.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_ssmcomp_obj_pt {S T V : Scheme.{u}} (ρ : S ⟶ T) {X : Scheme.{u}} (ξ : X ⟶ S)
    (ρi : T ⟶ V) :
    ((HodgeAtoms.schemeStackMap (ρ ≫ ρi)).app (.mk (op X))).toFunctor.obj (aux_ptφ ξ) =
      ((HodgeAtoms.schemeStackMap ρi).app (.mk (op X))).toFunctor.obj
        (aux_ptφ (ξ ≫ ρ)) := by
  rw [aux_ptφ_eq, aux_ptφ_eq, schemeStackMap_app_obj_point, schemeStackMap_app_obj_point,
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The universal `β` whiskered by a classifying morphism: from the `ρ2`-route to the
`ρ1`-route over `S`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_beta_ssm {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (ρ : S ⟶ U.π.U) :
    ((HodgeAtoms.schemeStackMap (ρ ≫ U.ρ2) ≫ U.A.map) :
      (schemeStack S).toSchPseudofunctor ⟶ U.N.source.X.toSchPseudofunctor) ≅
    ((HodgeAtoms.schemeStackMap (ρ ≫ U.ρ1) ≫ U.A.map) :
      (schemeStack S).toSchPseudofunctor ⟶ U.N.source.X.toSchPseudofunctor) :=
  @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor U.N.source.X.toSchPseudofunctor _ _
      (eqToIso (schemeStackMap_comp_eq ρ U.ρ2)) U.A.map ≪≫
    @Bicategory.associator SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor U.N.source.X.toSchPseudofunctor
      (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap U.ρ2) U.A.map ≪≫
    @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor U.N.source.X.toSchPseudofunctor
      (HodgeAtoms.schemeStackMap ρ) _ _ U.β ≪≫
    (@Bicategory.associator SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor U.N.source.X.toSchPseudofunctor
      (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap U.ρ1) U.A.map).symm ≪≫
    (@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor U.N.source.X.toSchPseudofunctor _ _
      (eqToIso (schemeStackMap_comp_eq ρ U.ρ1)) U.A.map).symm

set_option backward.isDefEq.respectTransparency false in
/-- The first lift isomorphism over a classifying morphism, with the reflexivity `β`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_alpha1_ssm {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (ρ : S ⟶ U.π.U) :
    (((HodgeAtoms.schemeStackMap (ρ ≫ U.ρ1) ≫ U.ψ) ≫
        (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) ≫ U.ν.nu.left :
      (schemeStack S).toSchPseudofunctor ⟶ (U.W.W.toStackOver U.Y).X.toSchPseudofunctor) ≅
    (HodgeAtoms.schemeStackMap (ρ ≫ U.ρ1) ≫
      (U.A.map ≫ (U.N.nu.left ≫ U.fZ.left))) :=
  aux_alpha2 (schemeStack S).toSchPseudofunctor
    (schemeStack U.A.U).toSchPseudofunctor
    (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
    U.ν.source.X.toSchPseudofunctor (U.W.W.toStackOver U.Y).X.toSchPseudofunctor
    U.N.source.X.toSchPseudofunctor
    (HodgeAtoms.schemeStackMap (ρ ≫ U.ρ1)) (HodgeAtoms.schemeStackMap (ρ ≫ U.ρ1)) U.ψ
    (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left U.ν.nu.left U.A.map
    (U.N.nu.left ≫ U.fZ.left) U.αU (Iso.refl _)

set_option backward.isDefEq.respectTransparency false in
/-- The second lift isomorphism over a classifying morphism, with the whiskered `β`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_alpha2_ssm {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (ρ : S ⟶ U.π.U) :
    (((HodgeAtoms.schemeStackMap (ρ ≫ U.ρ2) ≫ U.ψ) ≫
        (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) ≫ U.ν.nu.left :
      (schemeStack S).toSchPseudofunctor ⟶ (U.W.W.toStackOver U.Y).X.toSchPseudofunctor) ≅
    (HodgeAtoms.schemeStackMap (ρ ≫ U.ρ1) ≫
      (U.A.map ≫ (U.N.nu.left ≫ U.fZ.left))) :=
  aux_alpha2 (schemeStack S).toSchPseudofunctor
    (schemeStack U.A.U).toSchPseudofunctor
    (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
    U.ν.source.X.toSchPseudofunctor (U.W.W.toStackOver U.Y).X.toSchPseudofunctor
    U.N.source.X.toSchPseudofunctor
    (HodgeAtoms.schemeStackMap (ρ ≫ U.ρ1)) (HodgeAtoms.schemeStackMap (ρ ≫ U.ρ2)) U.ψ
    (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left U.ν.nu.left U.A.map
    (U.N.nu.left ≫ U.fZ.left) U.αU (aux_beta_ssm U ρ)

set_option backward.isDefEq.respectTransparency false in
/-- The universal `ηR0` whiskered by a classifying morphism.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_eta_ssm {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (ρ : S ⟶ U.π.U) :
    ((HodgeAtoms.schemeStackMap (ρ ≫ U.ρ1) ≫ U.ψ) : (schemeStack S).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor) ≅
      ((HodgeAtoms.schemeStackMap (ρ ≫ U.ρ2) ≫ U.ψ) : (schemeStack S).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor) :=
  @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (eqToIso (schemeStackMap_comp_eq ρ U.ρ1)) U.ψ ≪≫
    @Bicategory.associator SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
      (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap U.ρ1) U.ψ ≪≫
    @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
      (HodgeAtoms.schemeStackMap ρ) _ _ U.ηR0 ≪≫
    (@Bicategory.associator SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
      (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap U.ρ2) U.ψ).symm ≪≫
    (@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (eqToIso (schemeStackMap_comp_eq ρ U.ρ2)) U.ψ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The `ρ1`-composite classifying morphism transported along `aux_m_eq` (`snd` route).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_ssmiso_snd {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) :
    ((HodgeAtoms.schemeStackMap q ≫ HodgeAtoms.schemeStackMap U.ρ1) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.A.U).toSchPseudofunctor) ≅
      ((HodgeAtoms.schemeStackMap p ≫ HodgeAtoms.schemeStackMap U.ρ1) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.A.U).toSchPseudofunctor) :=
  @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor
      ((HodgeAtoms.schemeStackMap q) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.π.U).toSchPseudofunctor) _ _ U.e2.symm ≪≫
    (@Bicategory.associator SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map) (schemeStack U.A.U).toSchPseudofunctor
      ((HodgeAtoms.schemeStackMap q) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.π.U).toSchPseudofunctor) U.m (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map)).symm ≪≫
    @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map) (schemeStack U.A.U).toSchPseudofunctor _ _
      (aux_m_eq U p q hw) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map) ≪≫
    @Bicategory.associator SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map) (schemeStack U.A.U).toSchPseudofunctor
      ((HodgeAtoms.schemeStackMap p) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.π.U).toSchPseudofunctor) U.m (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map) ≪≫
    @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor
      ((HodgeAtoms.schemeStackMap p) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.π.U).toSchPseudofunctor) _ _ U.e2

set_option backward.isDefEq.respectTransparency false in
/-- The `ρ2`-composite classifying morphism transported along `aux_m_eq` (`fst` route).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_ssmiso_fst {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) :
    ((HodgeAtoms.schemeStackMap q ≫ HodgeAtoms.schemeStackMap U.ρ2) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.A.U).toSchPseudofunctor) ≅
      ((HodgeAtoms.schemeStackMap p ≫ HodgeAtoms.schemeStackMap U.ρ2) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.A.U).toSchPseudofunctor) :=
  @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor
      ((HodgeAtoms.schemeStackMap q) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.π.U).toSchPseudofunctor) _ _ U.e1.symm ≪≫
    (@Bicategory.associator SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map) (schemeStack U.A.U).toSchPseudofunctor
      ((HodgeAtoms.schemeStackMap q) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.π.U).toSchPseudofunctor) U.m (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map)).symm ≪≫
    @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map) (schemeStack U.A.U).toSchPseudofunctor _ _
      (aux_m_eq U p q hw) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map) ≪≫
    @Bicategory.associator SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map) (schemeStack U.A.U).toSchPseudofunctor
      ((HodgeAtoms.schemeStackMap p) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.π.U).toSchPseudofunctor) U.m (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map) ≪≫
    @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor
      ((HodgeAtoms.schemeStackMap p) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.π.U).toSchPseudofunctor) _ _ U.e1

set_option backward.isDefEq.respectTransparency false in
/-- The `ρ1`-lift transported along `aux_m_eq`, whiskered by `ψ` (`snd` route).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_Phiiso_snd {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) :
    ((HodgeAtoms.schemeStackMap (q ≫ U.ρ1) ≫ U.ψ) : (schemeStack S).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor) ≅
      ((HodgeAtoms.schemeStackMap (p ≫ U.ρ1) ≫ U.ψ) : (schemeStack S).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor) :=
  @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (eqToIso (schemeStackMap_comp_eq q U.ρ1)) U.ψ ≪≫
    @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (aux_ssmiso_snd U p q hw) U.ψ ≪≫
    (@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (eqToIso (schemeStackMap_comp_eq p U.ρ1)) U.ψ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The `ρ2`-lift transported along `aux_m_eq`, whiskered by `ψ` (`fst` route).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_Phiiso_fst {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) :
    ((HodgeAtoms.schemeStackMap (q ≫ U.ρ2) ≫ U.ψ) : (schemeStack S).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor) ≅
      ((HodgeAtoms.schemeStackMap (p ≫ U.ρ2) ≫ U.ψ) : (schemeStack S).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor) :=
  @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (eqToIso (schemeStackMap_comp_eq q U.ρ2)) U.ψ ≪≫
    @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (aux_ssmiso_fst U p q hw) U.ψ ≪≫
    (@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack S).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor _ _
      (eqToIso (schemeStackMap_comp_eq p U.ρ2)) U.ψ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The `φ`-image of the `ξ`-point is the `(ξ ≫ φ)`-point, for general scheme maps.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_ssm_obj_pt_gen {Q T X : Scheme.{u}} (φ : Q ⟶ T) (ξ : X ⟶ Q) :
    ((HodgeAtoms.schemeStackMap φ).app (.mk (op X))).toFunctor.obj (aux_ptφ ξ) =
      aux_ptφ (ξ ≫ φ) := by
  rw [aux_ptφ_eq, aux_ptφ_eq]
  exact schemeStackMap_app_obj_point φ (ψ := ξ) (b := op X)

/-- Composing a classifying morphism with `ρ1`/`ρ2` depends only on its composite to
the representing space.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_rho_comp_eq {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) {X : Scheme.{u}} (ξ : X ⟶ S) :
    ξ ≫ q ≫ U.ρ1 = ξ ≫ p ≫ U.ρ1 ∧ ξ ≫ q ≫ U.ρ2 = ξ ≫ p ≫ U.ρ2 := by
  have h1 : yoneda.map (q ≫ U.ρ1) = yoneda.map (p ≫ U.ρ1) := by
    rw [Functor.map_comp, Functor.map_comp, U.hρ1map, ← Category.assoc,
      ← Category.assoc, hw]
  have h2 : yoneda.map (q ≫ U.ρ2) = yoneda.map (p ≫ U.ρ2) := by
    rw [Functor.map_comp, Functor.map_comp, U.hρ2map, ← Category.assoc,
      ← Category.assoc, hw]
  exact ⟨yoneda.map_injective (by rw [Functor.map_comp, h1, ← Functor.map_comp]),
    yoneda.map_injective (by rw [Functor.map_comp, h2, ← Functor.map_comp])⟩

/-- The `(ρ ≫ ρi)`-image of the `ξ`-point is the `ρi`-image of the `ρ`-image.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_ssmcomp2_obj_pt {S T V : Scheme.{u}} (ρ : S ⟶ T) {X : Scheme.{u}} (ξ : X ⟶ S)
    (ρi : T ⟶ V) :
    ((HodgeAtoms.schemeStackMap (ρ ≫ ρi)).app (.mk (op X))).toFunctor.obj (aux_ptφ ξ) =
      ((HodgeAtoms.schemeStackMap ρi).app (.mk (op X))).toFunctor.obj
        (((HodgeAtoms.schemeStackMap ρ).app (.mk (op X))).toFunctor.obj (aux_ptφ ξ)) := by
  rw [aux_ssmcomp_obj_pt ρ ξ ρi, aux_ssm_obj_pt_gen ρ ξ]

/-- Fibre of `aux_ssmiso_snd` at a classifying point is the `eqToHom` of the object
equality (the fibre category is discrete).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_ssmiso_snd_fibre {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) {X : Scheme.{u}} (ξ : X ⟶ S) :
    (((aux_ssmiso_snd U p q hw).hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ ξ)) =
      eqToHom (show
        ((((HodgeAtoms.schemeStackMap q ≫ HodgeAtoms.schemeStackMap U.ρ1) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.A.U).toSchPseudofunctor).app
            (.mk (op X))).toFunctor.obj (aux_ptφ ξ)) =
          ((((HodgeAtoms.schemeStackMap p ≫ HodgeAtoms.schemeStackMap U.ρ1) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.A.U).toSchPseudofunctor).app
            (.mk (op X))).toFunctor.obj (aux_ptφ ξ)) from by
        have e : ∀ ρ : S ⟶ U.π.U,
            (((HodgeAtoms.schemeStackMap ρ ≫ HodgeAtoms.schemeStackMap U.ρ1) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.A.U).toSchPseudofunctor).app
                (.mk (op X))).toFunctor.obj (aux_ptφ ξ) =
              aux_ptφ (ξ ≫ ρ ≫ U.ρ1) := by
          intro ρ
          show ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op X))).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ρ).app (.mk (op X))).toFunctor.obj (aux_ptφ ξ)) = _
          rw [aux_ssm_obj_pt_gen ρ ξ]
          exact aux_ssm_obj_pt_gen U.ρ1 (ξ ≫ ρ)
        rw [e q, e p]
        exact congrArg aux_ptφ (aux_rho_comp_eq U p q hw ξ).1) := by
  haveI : CategoryTheory.IsDiscrete
      ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op X))) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  exact Subsingleton.elim _ _

/-- Fibre of `aux_ssmiso_fst` at a classifying point is the `eqToHom` of the object
equality (the fibre category is discrete).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_ssmiso_fst_fibre {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) {X : Scheme.{u}} (ξ : X ⟶ S) :
    (((aux_ssmiso_fst U p q hw).hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ ξ)) =
      eqToHom (show
        ((((HodgeAtoms.schemeStackMap q ≫ HodgeAtoms.schemeStackMap U.ρ2) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.A.U).toSchPseudofunctor).app
            (.mk (op X))).toFunctor.obj (aux_ptφ ξ)) =
          ((((HodgeAtoms.schemeStackMap p ≫ HodgeAtoms.schemeStackMap U.ρ2) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.A.U).toSchPseudofunctor).app
            (.mk (op X))).toFunctor.obj (aux_ptφ ξ)) from by
        have e : ∀ ρ : S ⟶ U.π.U,
            (((HodgeAtoms.schemeStackMap ρ ≫ HodgeAtoms.schemeStackMap U.ρ2) : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack U.A.U).toSchPseudofunctor).app
                (.mk (op X))).toFunctor.obj (aux_ptφ ξ) =
              aux_ptφ (ξ ≫ ρ ≫ U.ρ2) := by
          intro ρ
          show ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op X))).toFunctor.obj
              (((HodgeAtoms.schemeStackMap ρ).app (.mk (op X))).toFunctor.obj (aux_ptφ ξ)) = _
          rw [aux_ssm_obj_pt_gen ρ ξ]
          exact aux_ssm_obj_pt_gen U.ρ2 (ξ ≫ ρ)
        rw [e q, e p]
        exact congrArg aux_ptφ (aux_rho_comp_eq U p q hw ξ).2) := by
  haveI : CategoryTheory.IsDiscrete
      ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op X))) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of `aux_Phiiso_snd` at a classifying point is an `eqToHom` under `ψ`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_Phiiso_snd_fibre {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) {X : Scheme.{u}} (ξ : X ⟶ S) :
    ∃ o : ((U.ψ.app (.mk (op X))).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (q ≫ U.ρ1)).app (.mk (op X))).toFunctor.obj
            (aux_ptφ ξ))) =
        ((U.ψ.app (.mk (op X))).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (p ≫ U.ρ1)).app (.mk (op X))).toFunctor.obj
            (aux_ptφ ξ))),
      (((aux_Phiiso_snd U p q hw).hom.as.app (.mk (op X))).toNatTrans.app
          (aux_ptφ ξ)) = eqToHom o := by
  refine ⟨congrArg _ (show
      (((HodgeAtoms.schemeStackMap (q ≫ U.ρ1)).app (.mk (op X))).toFunctor.obj
          (aux_ptφ ξ)) =
        (((HodgeAtoms.schemeStackMap (p ≫ U.ρ1)).app (.mk (op X))).toFunctor.obj
          (aux_ptφ ξ)) from by
    have h1 : (((HodgeAtoms.schemeStackMap (q ≫ U.ρ1)).app (.mk (op X))).toFunctor.obj
          (aux_ptφ ξ)) =
        aux_ptφ (ξ ≫ q ≫ U.ρ1) := by
      rw [aux_ssmcomp_obj_pt q ξ U.ρ1]
      exact aux_ssm_obj_pt_gen U.ρ1 (ξ ≫ q)
    have h2 : (((HodgeAtoms.schemeStackMap (p ≫ U.ρ1)).app (.mk (op X))).toFunctor.obj
          (aux_ptφ ξ)) =
        aux_ptφ (ξ ≫ p ≫ U.ρ1) := by
      rw [aux_ssmcomp_obj_pt p ξ U.ρ1]
      exact aux_ssm_obj_pt_gen U.ρ1 (ξ ≫ p)
    rw [h1, h2]
    exact congrArg aux_ptφ (aux_rho_comp_eq U p q hw ξ).1), ?_⟩
  simp only [aux_Phiiso_snd, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Cat.whiskerRight_app, Cat.Hom₂.comp_app, CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.inv,
    Pseudofunctor.StrongTrans.eqToHom_as_app, CategoryTheory.Cat.eqToHom_app,
    aux_ssmiso_snd_fibre, CategoryTheory.eqToHom_map, eqToHom_trans] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of `aux_Phiiso_fst` at a classifying point is an `eqToHom` under `ψ`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_Phiiso_fst_fibre {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) {X : Scheme.{u}} (ξ : X ⟶ S) :
    ∃ o : ((U.ψ.app (.mk (op X))).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (q ≫ U.ρ2)).app (.mk (op X))).toFunctor.obj
            (aux_ptφ ξ))) =
        ((U.ψ.app (.mk (op X))).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (p ≫ U.ρ2)).app (.mk (op X))).toFunctor.obj
            (aux_ptφ ξ))),
      (((aux_Phiiso_fst U p q hw).hom.as.app (.mk (op X))).toNatTrans.app
          (aux_ptφ ξ)) = eqToHom o := by
  refine ⟨congrArg _ (show
      (((HodgeAtoms.schemeStackMap (q ≫ U.ρ2)).app (.mk (op X))).toFunctor.obj
          (aux_ptφ ξ)) =
        (((HodgeAtoms.schemeStackMap (p ≫ U.ρ2)).app (.mk (op X))).toFunctor.obj
          (aux_ptφ ξ)) from by
    have h1 : (((HodgeAtoms.schemeStackMap (q ≫ U.ρ2)).app (.mk (op X))).toFunctor.obj
          (aux_ptφ ξ)) =
        aux_ptφ (ξ ≫ q ≫ U.ρ2) := by
      rw [aux_ssmcomp_obj_pt q ξ U.ρ2]
      exact aux_ssm_obj_pt_gen U.ρ2 (ξ ≫ q)
    have h2 : (((HodgeAtoms.schemeStackMap (p ≫ U.ρ2)).app (.mk (op X))).toFunctor.obj
          (aux_ptφ ξ)) =
        aux_ptφ (ξ ≫ p ≫ U.ρ2) := by
      rw [aux_ssmcomp_obj_pt p ξ U.ρ2]
      exact aux_ssm_obj_pt_gen U.ρ2 (ξ ≫ p)
    rw [h1, h2]
    exact congrArg aux_ptφ (aux_rho_comp_eq U p q hw ξ).2), ?_⟩
  simp only [aux_Phiiso_fst, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Cat.whiskerRight_app, Cat.Hom₂.comp_app, CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.inv,
    Pseudofunctor.StrongTrans.eqToHom_as_app, CategoryTheory.Cat.eqToHom_app,
    aux_ssmiso_fst_fibre, CategoryTheory.eqToHom_map, eqToHom_trans] <;> rfl

universe u₁ v₁ w₁ v w

/-- The object of a vertical composite of strong transformations between
`Cat`-valued pseudofunctors on a bicategory is the composite of the objects
(definitional).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_vcomp_app_obj {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {P Q R : Pseudofunctor B Cat.{v, w}} (F : P ⟶ Q) (G : Q ⟶ R)
    {b : B} (x : P.obj b) :
    ((F.vcomp G).app b).toFunctor.obj x =
      (G.app b).toFunctor.obj ((F.app b).toFunctor.obj x) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of `aux_beta_ssm` at a classifying point: the `β` fibre at the `ρ`-image,
conjugated by `eqToHom`s.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_beta_ssm_fibre {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (ρ : S ⟶ U.π.U) {X : Scheme.{u}} (ξ : X ⟶ S) :
    (((aux_beta_ssm U ρ).hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ ξ)) =
      eqToHom (congrArg (fun x => ((U.A.map.app (.mk (op X))).toFunctor.obj x))
        (aux_ssmcomp2_obj_pt ρ ξ U.ρ2)) ≫
        ((U.β.hom.as.app (.mk (op X))).toNatTrans.app
          (((HodgeAtoms.schemeStackMap ρ).app (.mk (op X))).toFunctor.obj
            (aux_ptφ ξ))) ≫
        eqToHom (congrArg (fun x => ((U.A.map.app (.mk (op X))).toFunctor.obj x))
          (aux_ssmcomp2_obj_pt ρ ξ U.ρ1).symm) := by
  simp only [aux_beta_ssm, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.Hom₂.comp_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans, CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app, CategoryTheory.eqToIso.hom,
    CategoryTheory.eqToIso.inv, Pseudofunctor.StrongTrans.eqToHom_as_app,
    CategoryTheory.Cat.eqToHom_app, aux_vcomp_app_obj, CategoryTheory.eqToHom_map, Category.comp_id, Category.id_comp,
    eqToHom_trans] <;> erw [Category.id_comp] <;> erw [Category.id_comp] <;>
    erw [Category.id_comp] <;> erw [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of `aux_eta_ssm` at a classifying point: the `ηR0` fibre at the `ρ`-image,
conjugated by `eqToHom`s.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_ssm_fibre {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (ρ : S ⟶ U.π.U) {X : Scheme.{u}} (ξ : X ⟶ S) :
    (((aux_eta_ssm U ρ).hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ ξ)) =
      eqToHom (congrArg (fun x => ((U.ψ.app (.mk (op X))).toFunctor.obj x))
        (aux_ssmcomp2_obj_pt ρ ξ U.ρ1)) ≫
        ((U.ηR0.hom.as.app (.mk (op X))).toNatTrans.app
          (((HodgeAtoms.schemeStackMap ρ).app (.mk (op X))).toFunctor.obj
            (aux_ptφ ξ))) ≫
        eqToHom (congrArg (fun x => ((U.ψ.app (.mk (op X))).toFunctor.obj x))
          (aux_ssmcomp2_obj_pt ρ ξ U.ρ2).symm) := by
  simp only [aux_eta_ssm, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.Hom₂.comp_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans, CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app, CategoryTheory.eqToIso.hom,
    CategoryTheory.eqToIso.inv, Pseudofunctor.StrongTrans.eqToHom_as_app,
    CategoryTheory.Cat.eqToHom_app, aux_vcomp_app_obj, CategoryTheory.eqToHom_map, Category.comp_id, Category.id_comp,
    eqToHom_trans] <;> erw [Category.id_comp] <;> erw [Category.id_comp] <;>
    erw [Category.id_comp] <;> erw [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of `aux_alpha1_ssm` at a classifying point is the `αU` fibre at the
`ρ1`-composite point.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_alpha1_ssm_fibre {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (ρ : S ⟶ U.π.U) {X : Scheme.{u}} (ξ : X ⟶ S) :
    (((aux_alpha1_ssm U ρ).hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ ξ)) =
      ((U.αU.hom.as.app (.mk (op X))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap (ρ ≫ U.ρ1)).app (.mk (op X))).toFunctor.obj
          (aux_ptφ ξ))) := by
  simp only [aux_alpha1_ssm, aux_alpha2_def, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Cat.whiskerRight_app, Cat.whiskerLeft_app, Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_hom_toNatTrans,
    Cat.associator_inv_toNatTrans, CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] <;>
    simp

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of `aux_alpha2_ssm` at a classifying point: the `αU` fibre followed by the
whiskered `β` fibre under `N.nu ≫ fZ`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_alpha2_ssm_fibre {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (ρ : S ⟶ U.π.U) {X : Scheme.{u}} (ξ : X ⟶ S) :
    (((aux_alpha2_ssm U ρ).hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ ξ)) =
      ((U.αU.hom.as.app (.mk (op X))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap (ρ ≫ U.ρ2)).app (.mk (op X))).toFunctor.obj
          (aux_ptφ ξ))) ≫
        (((U.N.nu.left ≫ U.fZ.left).app (.mk (op X))).toFunctor.map
          (((aux_beta_ssm U ρ).hom.as.app (.mk (op X))).toNatTrans.app (aux_ptφ ξ))) := by
  simp only [aux_alpha2_ssm, aux_alpha2_def, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Functor.comp_map,
    CategoryTheory.Cat.Hom.comp_toFunctor,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Cat.whiskerRight_app, Cat.whiskerLeft_app, Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_hom_toNatTrans,
    Cat.associator_inv_toNatTrans, CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  erw [Category.id_comp] <;> rfl

/-- Transport of the `β` fibre along an equality of classifying points.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_beta_nat_gen {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S X : Scheme.{u}} (ρ : S ⟶ U.π.U)
    {x y : (schemeStack U.π.U).toSchPseudofunctor.obj (.mk (op X))} (objEq : x = y) :
      ((U.β.hom.as.app (.mk (op X))).toNatTrans.app x) =
        eqToHom (congrArg (fun x => ((U.A.map.app (.mk (op X))).toFunctor.obj x))
          (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app
            (.mk (op X))).toFunctor.obj y) objEq)) ≫
        ((U.β.hom.as.app (.mk (op X))).toNatTrans.app y) ≫
        eqToHom (congrArg (fun x => ((U.A.map.app (.mk (op X))).toFunctor.obj x))
          (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app
            (.mk (op X))).toFunctor.obj y) objEq.symm)) := by
    exact Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq
      (U.β.hom.as.app (.mk (op X))).toNatTrans objEq
/-- The `κ`-relation fibre equation at a classifying point, in whiskered form.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
  theorem aux_eta_kappa_fib2' {K : Type u} [Field K] (U : AuxUniverseCtx K) {S : Scheme.{u}} : ∀ ρ : S ⟶ U.π.U,
      ((U.ν.nu.left.app (.mk (op S))).toFunctor.map
          (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left.app
            (.mk (op S))).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0
              (.mk (op S)))).app (aux_ptφ ρ)).inv))) ≫
        ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
          (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj
            (aux_ptφ ρ))) =
      ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj
          (aux_ptφ ρ))) ≫
        (((U.N.nu.left ≫ U.fZ.left).app (.mk (op S))).toFunctor.map
          ((U.β.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ ρ))) := by
    intro ρ
    have h := aux_eta_kappa_hfib2 U ρ
    simp only [Bicategory.whiskerRightIso_hom] at h
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
      Cat.Hom₂.comp_app, CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_inv, Iso.symm_hom,
      CategoryTheory.Iso.app_hom] at h ⊢
    exact h
set_option backward.isDefEq.respectTransparency false in
/-- The whiskered `ηR0` over a classifying morphism satisfies the lift condition
with the whiskered alphas.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_ssm_whisker {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (ρ : S ⟶ U.π.U) :
    Bicategory.whiskerRightIso
        (Bicategory.whiskerRightIso (aux_eta_ssm U ρ)
          (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) U.ν.nu.left ≪≫
        aux_alpha2_ssm U ρ = aux_alpha1_ssm U ρ := by
  have objEqpt : ((HodgeAtoms.schemeStackMap ρ).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) = aux_ptφ ρ := by
    rw [aux_ssm_obj_pt_gen ρ (𝟙 S), Category.id_comp ρ]
  have objEqx1 : ((HodgeAtoms.schemeStackMap (ρ ≫ U.ρ1)).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) =
      ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ ρ) := by
    rw [aux_ssmcomp_obj_pt ρ (𝟙 S) U.ρ1, Category.id_comp ρ]
  have objEqx2 : ((HodgeAtoms.schemeStackMap (ρ ≫ U.ρ2)).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) =
      ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj (aux_ptφ ρ) := by
    rw [aux_ssmcomp_obj_pt ρ (𝟙 S) U.ρ2, Category.id_comp ρ]
  have hα1 : ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ ρ))) =
      ((U.ν.nu.left.app (.mk (op S))).toFunctor.map
        (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left.app (.mk (op S))).toFunctor.map
          ((U.ηR0.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ ρ)))) ≫
      ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj (aux_ptφ ρ))) ≫
      (((U.N.nu.left ≫ U.fZ.left).app (.mk (op S))).toFunctor.map
        ((U.β.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ ρ))) := by
    have h := aux_eta_kappa_fib2' U ρ
    simp only [CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_inv] at h
    have h2 : ((U.ν.nu.left.app (.mk (op S))).toFunctor.map
          (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left.app (.mk (op S))).toFunctor.map
            ((U.ηR0.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ ρ)))) ≫
        (((U.ν.nu.left.app (.mk (op S))).toFunctor.map
          (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left.app (.mk (op S))).toFunctor.map
            ((U.ηR0.inv.as.app (.mk (op S))).toNatTrans.app (aux_ptφ ρ)))) ≫
          ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
            (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ ρ)))) =
      ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ ρ))) := by
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Iso.app_hom, ← Cat.Hom.toNatIso_hom,
        ← Pseudofunctor.StrongTrans.isoApp_hom, ← CategoryTheory.Iso.app_inv,
        ← Cat.Hom.toNatIso_inv, ← Pseudofunctor.StrongTrans.isoApp_inv,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← h2, h] <;> simp only [Category.assoc]
  refine aux_iso_eq_of_idpt _ _ ?_
  apply Iso.ext
  simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom,
    Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
    Cat.Hom₂.comp_app]
  rw [← aux_ptφ_eq (𝟙 S), aux_eta_ssm_fibre U ρ (𝟙 S), aux_alpha1_ssm_fibre U ρ (𝟙 S),
    aux_alpha2_ssm_fibre U ρ (𝟙 S), aux_beta_ssm_fibre U ρ (𝟙 S),
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.ηR0.hom.as.app (.mk (op S))).toNatTrans objEqpt,
    aux_beta_nat_gen U ρ objEqpt,
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.αU.hom.as.app (.mk (op S))).toNatTrans objEqx1,
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.αU.hom.as.app (.mk (op S))).toNatTrans objEqx2, hα1]
  simp [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map, eqToHom_trans,
    Category.assoc]
set_option backward.isDefEq.respectTransparency false in
/-- The `p`-route conjugate of the whiskered `ηR0` satisfies the same lift
condition over the second classifying morphism.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_ssm_whisker_p {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) :
    Bicategory.whiskerRightIso
        (Bicategory.whiskerRightIso
          (aux_Phiiso_snd U p q hw ≪≫ aux_eta_ssm U p ≪≫ (aux_Phiiso_fst U p q hw).symm)
          (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) U.ν.nu.left ≪≫
        aux_alpha2_ssm U q = aux_alpha1_ssm U q := by
  have objEqpt_q : ((HodgeAtoms.schemeStackMap q).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) = aux_ptφ q := by
    rw [aux_ssm_obj_pt_gen q (𝟙 S), Category.id_comp q]
  have objEqpt_p : ((HodgeAtoms.schemeStackMap p).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) = aux_ptφ p := by
    rw [aux_ssm_obj_pt_gen p (𝟙 S), Category.id_comp p]
  have objEqx1q : ((HodgeAtoms.schemeStackMap (q ≫ U.ρ1)).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) =
      ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ q) := by
    rw [aux_ssmcomp_obj_pt q (𝟙 S) U.ρ1, Category.id_comp q]
  have objEqx2q : ((HodgeAtoms.schemeStackMap (q ≫ U.ρ2)).app (.mk (op S))).toFunctor.obj
        (aux_ptφ (𝟙 S)) =
      ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj (aux_ptφ q) := by
    rw [aux_ssmcomp_obj_pt q (𝟙 S) U.ρ2, Category.id_comp q]
  have objEqρ1pt : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj
        (aux_ptφ p) =
      ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ q) := by
    rw [aux_ssm_obj_pt_gen U.ρ1 p, aux_ssm_obj_pt_gen U.ρ1 q]
    exact congrArg aux_ptφ (yoneda.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, U.hρ1map, ← Category.assoc,
        ← Category.assoc, hw]))
  have objEqρ2pt : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj
        (aux_ptφ p) =
      ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj (aux_ptφ q) := by
    rw [aux_ssm_obj_pt_gen U.ρ2 p, aux_ssm_obj_pt_gen U.ρ2 q]
    exact congrArg aux_ptφ (yoneda.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, U.hρ2map, ← Category.assoc,
        ← Category.assoc, hw]))
  have hβtrans : eqToHom (congrArg (fun x => ((U.A.map.app (.mk (op S))).toFunctor.obj x))
        objEqρ2pt.symm) ≫
      ((U.β.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ p)) ≫
      eqToHom (congrArg (fun x => ((U.A.map.app (.mk (op S))).toFunctor.obj x))
        objEqρ1pt) =
      ((U.β.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ q)) := by
    have h := aux_beta_fibre_transport U p q hw (eqToIso objEqρ2pt) (eqToIso objEqρ1pt)
      (Iso.refl _) (Iso.refl _)
    simp only [CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.eqToIso.hom, eqToIso.inv, Iso.refl_inv, Iso.refl_hom, CategoryTheory.eqToHom_map,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
    have h2 : (U.A.map.app (.mk (op S))).toFunctor.map
          (𝟙 (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ q))) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [h2] at h
    exact h.trans (Category.comp_id _)
  obtain ⟨o1, ho1⟩ := aux_Phiiso_snd_fibre U p q hw (𝟙 S)
  obtain ⟨o2, ho2⟩ := aux_Phiiso_fst_fibre U p q hw (𝟙 S)
  have hinv2 : ((aux_Phiiso_fst U p q hw).inv.as.app (.mk (op S))).toNatTrans.app
      (aux_ptφ (𝟙 S)) = eqToHom o2.symm := by
    have hΦf : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (aux_Phiiso_fst U p q hw) (.mk (op S)))).app (aux_ptφ (𝟙 S)) = eqToIso o2 := by
      apply Iso.ext
      simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom, CategoryTheory.eqToIso.hom]
      exact ho2
    have h := congrArg Iso.inv hΦf
    simpa only [CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_inv, eqToIso.inv] using h
  have hα1p : ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ p))) =
      ((U.ν.nu.left.app (.mk (op S))).toFunctor.map
        (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left.app (.mk (op S))).toFunctor.map
          ((U.ηR0.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ p)))) ≫
      ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op S))).toFunctor.obj (aux_ptφ p))) ≫
      (((U.N.nu.left ≫ U.fZ.left).app (.mk (op S))).toFunctor.map
        ((U.β.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ p))) := by
    have h := aux_eta_kappa_fib2' U p
    simp only [CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_inv] at h
    have h2 : ((U.ν.nu.left.app (.mk (op S))).toFunctor.map
          (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left.app (.mk (op S))).toFunctor.map
            ((U.ηR0.hom.as.app (.mk (op S))).toNatTrans.app (aux_ptφ p)))) ≫
        (((U.ν.nu.left.app (.mk (op S))).toFunctor.map
          (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left.app (.mk (op S))).toFunctor.map
            ((U.ηR0.inv.as.app (.mk (op S))).toNatTrans.app (aux_ptφ p)))) ≫
          ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
            (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ p)))) =
      ((U.αU.hom.as.app (.mk (op S))).toNatTrans.app
        (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op S))).toFunctor.obj (aux_ptφ p))) := by
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Iso.app_hom, ← Cat.Hom.toNatIso_hom,
        ← Pseudofunctor.StrongTrans.isoApp_hom, ← CategoryTheory.Iso.app_inv,
        ← Cat.Hom.toNatIso_inv, ← Pseudofunctor.StrongTrans.isoApp_inv,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← h2, h] <;> simp only [Category.assoc]
  refine aux_iso_eq_of_idpt _ _ ?_
  apply Iso.ext
  simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv, eqToIso.inv,
    Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
    Cat.Hom₂.comp_app]
  rw [← aux_ptφ_eq (𝟙 S), ho1, hinv2, aux_eta_ssm_fibre U p (𝟙 S),
    aux_alpha1_ssm_fibre U q (𝟙 S), aux_alpha2_ssm_fibre U q (𝟙 S),
    aux_beta_ssm_fibre U q (𝟙 S),
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.ηR0.hom.as.app (.mk (op S))).toNatTrans objEqpt_p,
    aux_beta_nat_gen U q objEqpt_q, ← hβtrans,
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.αU.hom.as.app (.mk (op S))).toNatTrans objEqx1q,
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.αU.hom.as.app (.mk (op S))).toNatTrans objEqx2q,
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.αU.hom.as.app (.mk (op S))).toNatTrans objEqρ1pt.symm,
    Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq (U.αU.hom.as.app (.mk (op S))).toNatTrans objEqρ2pt.symm, hα1p]
  simp [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map, eqToHom_trans,
    Category.assoc]
set_option backward.isDefEq.respectTransparency false in
/-- Transport of the `ηR0` fibre iso along a classifying morphism equality of points.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
  theorem aux_etaR0_nat {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S X : Scheme.{u}} (ρ : S ⟶ U.π.U) (χ : X ⟶ S) {φ : X ⟶ U.π.U}
    (objEq : ((HodgeAtoms.schemeStackMap ρ).app (.mk (op X))).toFunctor.obj
          (aux_ptφ χ) = aux_ptφ φ) :
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op X)))).app
          (((HodgeAtoms.schemeStackMap ρ).app (.mk (op X))).toFunctor.obj (aux_ptφ χ)) =
        ((U.ψ.app (.mk (op X))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op X))).toFunctor.obj y)
          objEq))) ≪≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op X)))).app
            (aux_ptφ φ) ≪≫
          (((U.ψ.app (.mk (op X))).toFunctor.mapIso (eqToIso (congrArg
            (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op X))).toFunctor.obj y)
            objEq)))).symm := by
    apply Iso.ext
    have h := Stacks.CategoryTheory.natTrans_app_eq_of_obj_eq
      (U.ηR0.hom.as.app (.mk (op X))).toNatTrans objEq
    simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
      CategoryTheory.eqToIso.hom, eqToIso.inv, CategoryTheory.eqToHom_map]
    exact h
set_option backward.isDefEq.respectTransparency false in
/-- Independence of the transported `ηR0` fibre of the classifying morphism: two
classifying morphisms agreeing over the presentation space `R.space` give the same
transported fibre, by uniqueness of lifts over `R0 ×_{R.space} R0` (the second
projection is étale, so generic points pull back to generic points; the `β`-route
fibres agree since both classify the same point of `R.space`).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_indep {K : Type u} [Field K] (U : AuxUniverseCtx K)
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
    {Q : Scheme.{u}} (φ₁ φ₂ : Q ⟶ U.π.U)
    (hπa : yoneda.map φ₁ ≫ U.π.a = yoneda.map φ₂ ≫ U.π.a)
    {aQ bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsA₁ : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁) ≅ aQ)
    (clsB₁ : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁) ≅ bQ)
    (clsA₂ : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₂) ≅ aQ)
    (clsB₂ : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₂) ≅ bQ) :
    aux_eta_tr U φ₁ clsA₁ clsB₁ = aux_eta_tr U φ₂ clsA₂ clsB₂ := by
  classical
  let hr := U.π.isEtaleAtlas.relativelyRepresentable
  let S : Scheme.{u} := hr.pullback U.π.a
  let p : S ⟶ U.π.U := hr.fst' U.π.a
  let q : S ⟶ U.π.U := hr.snd U.π.a
  have hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a := by
    rw [hr.map_fst' U.π.a]
    exact hr.w U.π.a
  haveI : Etale q := U.π.isEtaleAtlas.etale_snd U.π.a
  have hnormS : IsNormalScheme S := by
    haveI : IsNormalScheme U.π.U := U.hR0norm
    haveI : Stacks.AlgebraicGeometry.IsNormal U.π.U :=
      ⟨fun y => inferInstance, fun y => inferInstance⟩
    haveI : Smooth q := inferInstance
    have hX : Stacks.AlgebraicGeometry.IsNormal S := Stacks.AlgebraicGeometry.isNormal_of_smooth q
    exact ⟨fun x => hX.stalk_isDomain x, fun x => hX.stalk_normal x⟩
  have hlocS : IsLocallyNoetherian S := by
    haveI : IsLocallyNoetherian U.π.U := U.hR0loc
    exact LocallyOfFiniteType.isLocallyNoetherian q
  haveI : IsNormalScheme S := hnormS
  haveI : IsLocallyNoetherian S := hlocS
  have hgenS : ∀ η : genericPoints S,
      StackPoints.ofScheme
          (HodgeAtoms.schemeStackMap (q ≫ U.ρ1) ≫ U.A.map ≫ U.N.nu.left ≫ U.fZ.left) η.val ∈
        Set.range (Classical.choose (points_map_continuous (Y := U.W.W.toStack)
          U.ν.birationalOpenMap.left)) := by
    intro η
    have hgenq : q η.val ∈ genericPoints U.π.U :=
      Stacks.AlgebraicGeometry.genericPoints_map_of_generalizingMap (⇑q)
        (AlgebraicGeometry.Flat.generalizingMap q) η.property
    haveI : Smooth U.ρ1 := U.hρ1sm
    have hgenρ : U.ρ1 (q η.val) ∈ genericPoints U.A.U :=
      Stacks.AlgebraicGeometry.genericPoints_map_of_generalizingMap (⇑U.ρ1)
        (AlgebraicGeometry.Flat.generalizingMap U.ρ1) hgenq
    have hpt : StackPoints.ofScheme
          (HodgeAtoms.schemeStackMap (q ≫ U.ρ1) ≫ U.A.map ≫ U.N.nu.left ≫ U.fZ.left) η.val =
        StackPoints.ofScheme (U.A.map ≫ U.N.nu.left ≫ U.fZ.left) ((q ≫ U.ρ1) η.val) := by
      have hcomp : HodgeAtoms.schemeStackMap (q ≫ U.ρ1) ≫
            (U.A.map ≫ U.N.nu.left ≫ U.fZ.left) =
          (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (q ≫ U.ρ1))).vcomp
            (U.A.map ≫ U.N.nu.left ≫ U.fZ.left) := by
        rw [HodgeAtoms.schemeStackMap_def (q ≫ U.ρ1)]
        rfl
      rw [hcomp]
      exact StackPoints.ofScheme_precomp _ _ _
    rw [hpt]
    exact U.hgen ⟨U.ρ1 (q η.val), hgenρ⟩
  have hmEq : (HodgeAtoms.schemeStackMap q ≫ U.m) ≅
      (HodgeAtoms.schemeStackMap p ≫ U.m) := aux_m_eq U p q hw
  let χ : Q ⟶ S := hr.lift' φ₁ φ₂ hπa
  have hχp : χ ≫ p = φ₁ := hr.lift'_fst φ₁ φ₂ hπa
  have hχq : χ ≫ q = φ₂ := hr.lift'_snd φ₁ φ₂ hπa
  have ηeq : aux_eta_ssm U q =
      (aux_Phiiso_snd U p q hw ≪≫ aux_eta_ssm U p ≪≫ (aux_Phiiso_fst U p q hw).symm) :=
    (huniq U.ν S (HodgeAtoms.schemeStackMap (q ≫ U.ρ1) ≫ U.A.map ≫ U.N.nu.left ≫
      U.fZ.left) hgenS _ _ (aux_alpha1_ssm U q) (aux_alpha2_ssm U q)).unique
      (aux_eta_ssm_whisker U q) (aux_eta_ssm_whisker_p U p q hw)
  let ηp := aux_Phiiso_snd U p q hw ≪≫ aux_eta_ssm U p ≪≫ (aux_Phiiso_fst U p q hw).symm
  have hηpdef : ηp =
      aux_Phiiso_snd U p q hw ≪≫ aux_eta_ssm U p ≪≫ (aux_Phiiso_fst U p q hw).symm := rfl
  have ηeq' : aux_eta_ssm U q = ηp := ηeq
  have objEqχq : ((HodgeAtoms.schemeStackMap q).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ χ) = aux_ptφ φ₂ := by
    rw [aux_ssm_obj_pt_gen q χ, hχq]
  have objEqχp : ((HodgeAtoms.schemeStackMap p).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ χ) = aux_ptφ φ₁ := by
    rw [aux_ssm_obj_pt_gen p χ, hχp]
  have hfibχ : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (aux_eta_ssm U q)
        (.mk (op Q)))).app (aux_ptφ χ) =
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηp (.mk (op Q)))).app
        (aux_ptφ χ) :=
    congrArg (fun η => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η
      (.mk (op Q)))).app (aux_ptφ χ)) ηeq'
  have hηqχ : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (aux_eta_ssm U q)
        (.mk (op Q)))).app (aux_ptφ χ) =
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt q χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app
            (.mk (op Q))).toFunctor.obj y) objEqχq)))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ₂) ≪≫
        (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app
            (.mk (op Q))).toFunctor.obj y) objEqχq)))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt q χ U.ρ2).symm)) := by
    have step1 : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (aux_eta_ssm U q)
          (.mk (op Q)))).app (aux_ptφ χ) =
        ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
          (aux_ssmcomp2_obj_pt q χ U.ρ1))) ≪≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
            (((HodgeAtoms.schemeStackMap q).app (.mk (op Q))).toFunctor.obj
              (aux_ptφ χ)) ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt q χ U.ρ2).symm)) := by
      apply Iso.ext
      simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom,
        CategoryTheory.Functor.mapIso_hom, CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_map,
        aux_eta_ssm_fibre]
    rw [step1, aux_etaR0_nat U q χ objEqχq]
    simp only [← Iso.trans_assoc, ← CategoryTheory.Functor.mapIso_trans, eqToIso_trans]
  obtain ⟨o1, ho1⟩ := aux_Phiiso_snd_fibre U p q hw χ
  obtain ⟨o2, ho2⟩ := aux_Phiiso_fst_fibre U p q hw χ
  have hinv2 : ((aux_Phiiso_fst U p q hw).inv.as.app (.mk (op Q))).toNatTrans.app
      (aux_ptφ χ) = eqToHom o2.symm := by
    have hΦf : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (aux_Phiiso_fst U p q hw) (.mk (op Q)))).app (aux_ptφ χ) = eqToIso o2 := by
      apply Iso.ext
      simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom, CategoryTheory.eqToIso.hom]
      exact ho2
    have h := congrArg Iso.inv hΦf
    simpa only [CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_inv, eqToIso.inv] using h
  have step1p : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηp
        (.mk (op Q)))).app (aux_ptφ χ) =
      eqToIso o1 ≪≫
        ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
          (aux_ssmcomp2_obj_pt p χ U.ρ1))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (((HodgeAtoms.schemeStackMap p).app (.mk (op Q))).toFunctor.obj
            (aux_ptφ χ)) ≪≫
        ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
          (aux_ssmcomp2_obj_pt p χ U.ρ2).symm)) ≪≫
        (eqToIso o2).symm := by
    rw [hηpdef]
    apply Iso.ext
    simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv, eqToIso.inv,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom,
      Iso.symm_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app,
      Cat.Hom₂.comp_app, CategoryTheory.Functor.mapIso_hom, CategoryTheory.eqToIso.hom,
      CategoryTheory.eqToHom_map, aux_eta_ssm_fibre, ho1, hinv2]
    simp only [Category.assoc, eqToHom_trans]
  have hηpχ : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηp
        (.mk (op Q)))).app (aux_ptφ χ) =
      eqToIso o1 ≪≫
        ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
          (aux_ssmcomp2_obj_pt p χ U.ρ1))) ≪≫
        ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app
            (.mk (op Q))).toFunctor.obj y) objEqχp))) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ₁) ≪≫
        (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app
            (.mk (op Q))).toFunctor.obj y) objEqχp)))).symm ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
            (aux_ssmcomp2_obj_pt p χ U.ρ2).symm)) ≪≫
          (eqToIso o2).symm := by
    rw [step1p, aux_etaR0_nat U p χ objEqχp]
    simp only [Iso.trans_assoc]
  have objEqρ1φ : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁) =
      ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ₂) := by
    rw [aux_ssm_obj_pt_gen U.ρ1 φ₁, aux_ssm_obj_pt_gen U.ρ1 φ₂]
    exact congrArg aux_ptφ (yoneda.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, U.hρ1map, ← Category.assoc,
        ← Category.assoc, hπa]))
  have objEqρ2φ : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ₁) =
      ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ₂) := by
    rw [aux_ssm_obj_pt_gen U.ρ2 φ₁, aux_ssm_obj_pt_gen U.ρ2 φ₂]
    exact congrArg aux_ptφ (yoneda.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, U.hρ2map, ← Category.assoc,
        ← Category.assoc, hπa]))
  haveI : CategoryTheory.IsDiscrete
      ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have hclsAinv : clsA₁.inv =
      clsA₂.inv ≫ eqToHom objEqρ2φ.symm :=
    Subsingleton.elim _ _
  have hclsBhom : clsB₁.hom =
      eqToHom objEqρ1φ ≫ clsB₂.hom :=
    Subsingleton.elim _ _
  have hη1symm : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0
        (.mk (op Q)))).app (aux_ptφ φ₁)).symm =
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app
            (.mk (op Q))).toFunctor.obj y) objEqχp)))).symm ≪≫
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
          (aux_ssmcomp2_obj_pt p χ U.ρ2)))).symm ≪≫
      (eqToIso o2).symm ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηp
        (.mk (op Q)))).app (aux_ptφ χ)).symm ≪≫
      eqToIso o1 ≪≫
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
          (aux_ssmcomp2_obj_pt p χ U.ρ1))) ≪≫
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app
            (.mk (op Q))).toFunctor.obj y) objEqχp))) := by
    apply Iso.ext
    have hh := congrArg Iso.hom (congrArg Iso.symm hηpχ)
    simp only [CategoryTheory.Iso.trans_inv, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_hom, eqToIso.inv,
      CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_hom,
      Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, CategoryTheory.eqToIso.hom, eqToHom_trans,
      CategoryTheory.eqToHom_map, Category.assoc] at hh ⊢
    rw [hh]
    simp [CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_refl, Category.assoc]
  have hη2symm : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0
        (.mk (op Q)))).app (aux_ptφ φ₂)).symm =
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app
            (.mk (op Q))).toFunctor.obj y) objEqχq)))).symm ≪≫
      (((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
          (aux_ssmcomp2_obj_pt q χ U.ρ2)))).symm ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (aux_eta_ssm U q)
        (.mk (op Q)))).app (aux_ptφ χ)).symm ≪≫
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso
        ((aux_ssmcomp2_obj_pt q χ U.ρ1).trans (congrArg
          (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app
            (.mk (op Q))).toFunctor.obj y) objEqχq)))) := by
    apply Iso.ext
    have hh := congrArg Iso.hom (congrArg Iso.symm hηqχ)
    simp only [CategoryTheory.Iso.trans_inv, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_hom, eqToIso.inv,
      CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_hom,
      Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, CategoryTheory.eqToIso.hom, eqToHom_trans,
      CategoryTheory.eqToHom_map, Category.assoc] at hh ⊢
    rw [hh]
    simp [CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_refl, Category.assoc]
  have hT1 : aux_eta_tr U φ₁ clsA₁ clsB₁ =
      ((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (aux_ssmcomp2_obj_pt p χ U.ρ2))) ≪≫ ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y) objEqχp))) ≪≫ ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsA₁)).symm ≪≫ (eqToIso o2).symm ≪≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηp (.mk (op Q)))).app (aux_ptφ χ)).symm ≪≫ eqToIso o1 ≪≫ ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (aux_ssmcomp2_obj_pt p χ U.ρ1))) ≪≫ ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y) objEqχp))) ≪≫ ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsB₁)) := by
    rw [aux_eta_tr_def, hη1symm]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Iso.trans_inv,
      CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv, CategoryTheory.eqToIso.hom,
      eqToIso.inv, CategoryTheory.eqToHom_map, CategoryTheory.Functor.map_comp, eqToHom_trans,
      Category.assoc] <;> simp [CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_refl, Category.assoc]
  have hT2 : aux_eta_tr U φ₂ clsA₂ clsB₂ =
      ((((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (aux_ssmcomp2_obj_pt p χ U.ρ2))) ≪≫ ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj y) objEqχp))) ≪≫ ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsA₁)).symm ≪≫ (eqToIso o2).symm ≪≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηp (.mk (op Q)))).app (aux_ptφ χ)).symm ≪≫ eqToIso o1 ≪≫ ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (aux_ssmcomp2_obj_pt p χ U.ρ1))) ≪≫ ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (eqToIso (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj y) objEqχp))) ≪≫ ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsB₁)) := by
    rw [aux_eta_tr_def, hη2symm, congrArg Iso.symm hfibχ]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Iso.trans_inv,
      CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Functor.mapIso_inv, CategoryTheory.eqToIso.hom, eqToIso.inv,
      CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_hom,
      Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, CategoryTheory.eqToHom_map,
      CategoryTheory.Functor.map_comp, eqToHom_trans, Category.assoc] at ⊢
    rw [hclsAinv, hclsBhom]
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map, eqToHom_trans,
      Category.assoc] <;> simp [CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_refl, Category.assoc]
  exact hT1.trans hT2.symm

end HodgeAtoms.Stack
