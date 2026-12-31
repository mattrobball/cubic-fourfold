module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsBigFppfRepresentable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

open StacksBridge

attribute [local instance] CategoryTheory.uliftCategory

/-- The pointwise isomorphism presheaf of the two lifts to a two-fibre product is the
pullback of the pointwise isomorphism presheaf of the first components along the point
given by `Θ`: an isomorphism of the lifted values is a pair of an isomorphism of the first
values lying over `Θ` and an identity of the second values. -/
theorem isomPointwise_twoFibre_isPullback {E X : SchPseudofunctor.{0}} {U T : Scheme.{0}}
    (p : E ⟶ X) (u : (schemeStack U).toSchPseudofunctor ⟶ X)
    (a b : (schemeStack T).toSchPseudofunctor ⟶ E) (s : T ⟶ U)
    (σ : a ≫ p ≅ (HodgeAtoms.schemeStackMap s) ≫ u)
    (Θ : a ≫ p ≅ b ≫ p) :
    IsPullback
      (isomPointwiseComp (TauCeti.Stack.twoFiberProduct.fst p u)
          (TauCeti.Stack.twoFiberProduct.lift p u a (HodgeAtoms.schemeStackMap s) σ)
          (TauCeti.Stack.twoFiberProduct.lift p u b (HodgeAtoms.schemeStackMap s)
            (Θ.symm ≪≫ σ)) ≫
        (isomPointwiseIsoOfIso
          (TauCeti.Stack.twoFiberProduct.liftCompFst p u a (HodgeAtoms.schemeStackMap s) σ)
          (TauCeti.Stack.twoFiberProduct.liftCompFst p u b (HodgeAtoms.schemeStackMap s)
            (Θ.symm ≪≫ σ))).hom)
      (StacksBridge.isomPointwiseToBase _ _)
      (isomPointwiseComp p a b)
      (CategoryTheory.yonedaEquiv.symm ⟨𝟙 T, strongTransIsoCompAt Θ (mapObj (𝟙 T))⟩) := by
  classical
  have hcompAt_trans : ∀ {P G : SchPseudofunctor.{0}} {a a' a'' : P ⟶ G}
      (e : a ≅ a') (e' : a' ≅ a'') {W : Scheme.{0}} (x : P.obj ⟨op W⟩),
      (strongTransIsoCompAt (e ≪≫ e') x).hom =
        (strongTransIsoCompAt e x).hom ≫ (strongTransIsoCompAt e' x).hom := by
    intro P G a a' a'' e e' W x
    simp [strongTransIsoCompAt_hom]
  have hcompAt_liftCompFst : ∀
      {a : (schemeStack T).toSchPseudofunctor ⟶ E}
      {b : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
      {e : a ≫ p ≅ b ≫ u} {W : Scheme.{0}}
      (x : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩),
      strongTransIsoCompAt (TauCeti.Stack.twoFiberProduct.liftCompFst p u a b e) x =
        Iso.refl _ := by
    intro a b e W x
    apply Iso.ext
    rw [strongTransIsoCompAt_hom]
    simp only [TauCeti.Stack.twoFiberProduct.liftCompFst,
      Pseudofunctor.StrongTrans.isoMk_hom_as_app]
    rfl
  have haaIso : ∀ {a : (schemeStack T).toSchPseudofunctor ⟶ E}
      {b : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
      {e : a ≫ p ≅ b ≫ u} {V : Scheme.{0}} (v : V ⟶ T),
      (((TauCeti.Stack.twoFiberProduct.lift p u a b e).app ⟨op V⟩).toFunctor.obj
          (mapObj v)).iso.hom =
        (strongTransIsoCompAt e (mapObj v)).hom := by
    intro a b e V v
    show (((TauCeti.Stack.twoFiberProduct.liftApp p u a b e ⟨op V⟩).obj
        (mapObj v)).iso).hom =
      (strongTransIsoCompAt e (mapObj v)).hom
    simp only [TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
      TauCeti.Stack.twoFiberProduct.liftIso_hom, ← strongTransIsoCompAt_hom]
  have hk_hom : ∀ {V : Scheme.{0}} (v : V ⟶ T)
      (J : ((TauCeti.Stack.twoFiberProduct.lift p u a (HodgeAtoms.schemeStackMap s) σ).app
          ⟨op V⟩).toFunctor.obj (mapObj v) ≅
        ((TauCeti.Stack.twoFiberProduct.lift p u b (HodgeAtoms.schemeStackMap s)
          (Θ.symm ≪≫ σ)).app ⟨op V⟩).toFunctor.obj (mapObj v)),
      ((isomPointwiseComp (TauCeti.Stack.twoFiberProduct.fst p u)
          (TauCeti.Stack.twoFiberProduct.lift p u a (HodgeAtoms.schemeStackMap s) σ)
          (TauCeti.Stack.twoFiberProduct.lift p u b (HodgeAtoms.schemeStackMap s)
            (Θ.symm ≪≫ σ)) ≫
        (isomPointwiseIsoOfIso
          (TauCeti.Stack.twoFiberProduct.liftCompFst p u a (HodgeAtoms.schemeStackMap s) σ)
          (TauCeti.Stack.twoFiberProduct.liftCompFst p u b (HodgeAtoms.schemeStackMap s)
            (Θ.symm ≪≫ σ))).hom).app (op V) ⟨v, J⟩) =
        ⟨v, ⟨J.hom.fst, J.inv.fst,
          by
            have h := congrArg (fun f => f.fst) J.hom_inv_id
            simp only [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
              TauCeti.Stack.twoFiberProduct.liftApp_obj_fst,
              CategoricalPullback.comp_fst, CategoricalPullback.id_fst] at h ⊢
            exact h,
          by
            have h := congrArg (fun f => f.fst) J.inv_hom_id
            simp only [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
              TauCeti.Stack.twoFiberProduct.liftApp_obj_fst,
              CategoricalPullback.comp_fst, CategoricalPullback.id_fst] at h ⊢
            exact h⟩⟩ := by
    intro V v J
    show ((isomPointwiseIsoOfIso _ _).hom).app (op V)
        ((isomPointwiseComp _ _ _).app (op V) ⟨v, J⟩) = _
    rw [isomPointwiseComp_apply, isomPointwiseIsoOfIso_apply,
      hcompAt_liftCompFst, hcompAt_liftCompFst]
    simp only [Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
    refine congrArg (Sigma.mk v) (Iso.ext ?_)
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      TauCeti.Stack.twoFiberProduct.fst_app_toFunctor, CategoricalPullback.π₁_map,
      Category.id_comp, Category.comp_id]
    show (𝟙 _) ≫ J.hom.fst ≫ (𝟙 _) = J.hom.fst
    rw [Category.id_comp, Category.comp_id]
  have hJw : ∀ {V : Scheme.{0}} (v : V ⟶ T)
      (J : ((TauCeti.Stack.twoFiberProduct.lift p u a (HodgeAtoms.schemeStackMap s) σ).app
          ⟨op V⟩).toFunctor.obj (mapObj v) ≅
        ((TauCeti.Stack.twoFiberProduct.lift p u b (HodgeAtoms.schemeStackMap s)
          (Θ.symm ≪≫ σ)).app ⟨op V⟩).toFunctor.obj (mapObj v)),
      (p.app ⟨op V⟩).toFunctor.map J.hom.fst =
        (strongTransIsoCompAt Θ (mapObj v)).hom := by
    intro V v J
    have hw := J.hom.w
    have hsnd : J.hom.snd = 𝟙 _ := Discrete.hom_eq
    simp only [hsnd, Functor.map_id, Category.comp_id, haaIso, hcompAt_trans,
      strongTransIsoCompAt_symm, Iso.symm_hom] at hw
    have hcancel : (p.app ⟨op V⟩).toFunctor.map J.hom.fst ≫
        (strongTransIsoCompAt Θ (mapObj v)).inv = 𝟙 _ := by
      refine (cancel_mono ((strongTransIsoCompAt σ (mapObj v)).hom)).mp ?_
      rw [Category.assoc, hw]
      simp
    calc (p.app ⟨op V⟩).toFunctor.map J.hom.fst
        = (p.app ⟨op V⟩).toFunctor.map J.hom.fst ≫
          ((strongTransIsoCompAt Θ (mapObj v)).inv ≫
            (strongTransIsoCompAt Θ (mapObj v)).hom) := by
          rw [Iso.inv_hom_id, Category.comp_id]
      _ = ((p.app ⟨op V⟩).toFunctor.map J.hom.fst ≫
            (strongTransIsoCompAt Θ (mapObj v)).inv) ≫
          (strongTransIsoCompAt Θ (mapObj v)).hom := (Category.assoc _ _ _).symm
      _ = (strongTransIsoCompAt Θ (mapObj v)).hom := by
          rw [hcancel, Category.id_comp]
  have hzΘ : ∀ {V : Scheme.{0}} (v : V ⟶ T),
      ((CategoryTheory.yonedaEquiv (F := StacksBridge.isomPointwise (a.vcomp p) (b.vcomp p))).symm
          ⟨𝟙 T, strongTransIsoCompAt Θ (mapObj (𝟙 T))⟩).app (op V) v =
        Sigma.mk (v ≫ 𝟙 T) (transpIso (α := a ≫ p) (β := b ≫ p) v
          (strongTransIsoCompAt Θ (mapObj (𝟙 T)))) :=
    fun v => rfl
  have htranspΘ : ∀ {V : Scheme.{0}} (v : V ⟶ T),
      transpIso (α := a ≫ p) (β := b ≫ p) v (strongTransIsoCompAt Θ (mapObj (𝟙 T))) =
        strongTransIsoCompAt Θ (mapObj v) := by
    intro V v
    exact transpIso_strongTransIsoCompAt_self Θ v (𝟙 T)
  have hcomm : ∀ {V : Scheme.{0}} (v : V ⟶ T)
      (J : ((TauCeti.Stack.twoFiberProduct.lift p u a (HodgeAtoms.schemeStackMap s) σ).app
          ⟨op V⟩).toFunctor.obj (mapObj v) ≅
        ((TauCeti.Stack.twoFiberProduct.lift p u b (HodgeAtoms.schemeStackMap s)
          (Θ.symm ≪≫ σ)).app ⟨op V⟩).toFunctor.obj (mapObj v)),
      (isomPointwiseComp p a b).app (op V)
          (((isomPointwiseComp (TauCeti.Stack.twoFiberProduct.fst p u)
              (TauCeti.Stack.twoFiberProduct.lift p u a (HodgeAtoms.schemeStackMap s) σ)
              (TauCeti.Stack.twoFiberProduct.lift p u b (HodgeAtoms.schemeStackMap s)
                (Θ.symm ≪≫ σ)) ≫
            (isomPointwiseIsoOfIso
              (TauCeti.Stack.twoFiberProduct.liftCompFst p u a (HodgeAtoms.schemeStackMap s) σ)
              (TauCeti.Stack.twoFiberProduct.liftCompFst p u b (HodgeAtoms.schemeStackMap s)
                (Θ.symm ≪≫ σ))).hom).app (op V) ⟨v, J⟩)) =
        ((CategoryTheory.yonedaEquiv (F := StacksBridge.isomPointwise (a.vcomp p) (b.vcomp p))).symm
          ⟨𝟙 T, strongTransIsoCompAt Θ (mapObj (𝟙 T))⟩).app (op V) v := by
    intro V v J
    rw [isomPointwiseComp_apply, hk_hom, hzΘ, htranspΘ]
    refine Sigma.ext (Category.comp_id v) (heq_of_eq ?_)
    refine Iso.ext ?_
    simp only [Functor.mapIso_hom]
    exact hJw v J
  refine Stacks.CategoryTheory.Presheaf.isPullback_of_forall_app ?_ (fun Vop => ?_)
  · apply CategoryTheory.NatTrans.ext
    funext V
    refine ConcreteCategory.ext_apply fun ⟨v, J⟩ => ?_
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [isomPointwiseToBase_app]
    exact hcomm v J
  · obtain ⟨V⟩ := Vop
    rw [CategoryTheory.Limits.Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine ConcreteCategory.ext_apply fun ⟨v, J⟩ => ?_
      simp only [ConcreteCategory.comp_apply]
      rw [isomPointwiseToBase_app]
      exact hcomm v J
    · intro x₁ y₁ h
      obtain ⟨v, J⟩ := x₁
      obtain ⟨v', J'⟩ := y₁
      obtain ⟨ht, hf0eq⟩ := h
      rw [isomPointwiseToBase_app, isomPointwiseToBase_app] at hf0eq
      have hv : v = v' := hf0eq
      subst hv
      rw [hk_hom v J, hk_hom v J'] at ht
      have hfsteq : J.hom.fst = J'.hom.fst :=
        congrArg Iso.hom (eq_of_heq (Sigma.mk.inj_iff.mp ht).2)
      refine congrArg (Sigma.mk v) (Iso.ext ?_)
      apply CategoricalPullback.hom_ext
      · exact hfsteq
      · exact Discrete.hom_eq
    · intro x₂ x₃ hx
      obtain ⟨v, i₁⟩ := x₂
      rw [isomPointwiseComp_apply, hzΘ] at hx
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hx
      have hv : v = x₃ := h1.trans (Category.comp_id x₃)
      subst hv
      have hi : (p.app ⟨op V⟩).toFunctor.mapIso i₁ =
          strongTransIsoCompAt Θ (mapObj v) :=
        (eq_of_heq h2).trans (htranspΘ v)
      have hihom : (p.app ⟨op V⟩).toFunctor.map i₁.hom =
          (strongTransIsoCompAt Θ (mapObj v)).hom := by
        have h2 := congrArg Iso.hom hi
        simpa using h2
      have hw' : (p.app ⟨op V⟩).toFunctor.map i₁.hom ≫
            (((TauCeti.Stack.twoFiberProduct.lift p u b (HodgeAtoms.schemeStackMap s)
              (Θ.symm ≪≫ σ)).app ⟨op V⟩).toFunctor.obj (mapObj v)).iso.hom =
          (((TauCeti.Stack.twoFiberProduct.lift p u a (HodgeAtoms.schemeStackMap s) σ).app
              ⟨op V⟩).toFunctor.obj (mapObj v)).iso.hom ≫
            (u.app ⟨op V⟩).toFunctor.map (𝟙 _) := by
        simp only [haaIso, hcompAt_trans, strongTransIsoCompAt_symm, Iso.symm_hom,
          Functor.map_id, Category.comp_id, hihom, Category.assoc, Iso.hom_inv_id,
          Iso.hom_inv_id_assoc, Category.id_comp]
        exact ((congrArg (_ ≫ ·) ((u.app ⟨op V⟩).toFunctor.map_id _)).trans
          (Category.comp_id _)).symm
      refine ⟨Sigma.mk v (CategoricalPullback.mkIso i₁ (Iso.refl _) hw'), ?_, ?_⟩
      · rw [hk_hom]
        refine congrArg (Sigma.mk v) (Iso.ext ?_)
        rfl
      · rw [isomPointwiseToBase_app]

end HodgeAtoms.Stack
