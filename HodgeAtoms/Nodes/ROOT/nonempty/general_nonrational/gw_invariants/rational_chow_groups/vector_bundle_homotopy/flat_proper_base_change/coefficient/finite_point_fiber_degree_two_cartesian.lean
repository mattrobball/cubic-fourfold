module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Transport of the finite point fibre degree along a 2-Cartesian square: the
apex is the 2-fibre product of the middle and base stacks, so the fibre of the
top map over a field-valued point of the apex is the fibre of the bottom map
over the same point read through the left map, and the two finite scheme
representations (when either exists) have the same finrank over the field.
Tested on the identity chart and on the blow-up of `A^2` at `0` with `g = id`
(both degrees `1`). -/
@[blueprint "finite_point_fiber_degree_two_cartesian"]
theorem finitePointFiberDegree_isTwoCartesian {F : Type u} [Field F]
    {S₁ S₂ B D : StackInGroupoids.{u}}
    (top : StackInGroupoids.Hom S₁ B) (left : StackInGroupoids.Hom S₁ S₂)
    (right : StackInGroupoids.Hom B D) (bottom : StackInGroupoids.Hom S₂ D)
    (hcart : IsTwoCartesian top left right bottom)
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) S₁) :
    finitePointFiberDegree top (t.vcomp top) =
      finitePointFiberDegree bottom ((t.vcomp left).vcomp bottom) := by
  obtain ⟨Q, hapex, hfst, hsnd⟩ := hcart
  let θ := (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm
  let γ : (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
    t.vcomp top
  let lam : (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor ⟶ D.toSchPseudofunctor :=
    (t.vcomp left).vcomp bottom
  let eψ : S₁.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} right bottom :=
    twoFibreProductLift right bottom top left θ
  have heψ : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((twoFibreProductLift right bottom top left θ).app b).toFunctor.IsEquivalence :=
    fun b => twoCartesianSquareAt_lift_app_isEquivalence Q top left hapex hfst hsnd b
  let lift₁ : TauCeti.Stack.twoFiberProduct.{u + 1, u} top γ ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} γ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom) :=
    twoFibreProductLift γ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} top γ)
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} top γ) ≫ eψ)
      ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} top γ).symm ≪≫
        (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} top γ)
          (twoFibreProductLift_fstIso right bottom top left θ)).symm ≪≫
        (α_ _ _ _).symm)
  let pasting : TauCeti.Stack.twoFiberProduct.{u + 1, u} γ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (γ ≫ right) bottom :=
    TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} right bottom γ
  let cIso : γ ≫ right ≅ lam :=
    (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso t θ ≪≫ (α_ _ _ _).symm
  let swap₁ : TauCeti.Stack.twoFiberProduct.{u + 1, u} (γ ≫ right) bottom ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} bottom (γ ≫ right) :=
    TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (γ ≫ right) bottom
  let lift₂ : TauCeti.Stack.twoFiberProduct.{u + 1, u} bottom (γ ≫ right) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} bottom lam :=
    twoFibreProductLift bottom lam
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} bottom (γ ≫ right))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} bottom (γ ≫ right))
      ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} bottom (γ ≫ right)) ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} bottom (γ ≫ right)) cIso)
  let Φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} top γ ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} bottom lam :=
    lift₁ ≫ pasting ≫ swap₁ ≫ lift₂
  have hsndΦ : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} top γ).obj b),
      (((Φ.app b).toFunctor.obj x) : (TauCeti.Stack.twoFiberProduct.{u + 1, u} bottom lam).obj b).snd =
        x.snd := by
    intro b x
    rfl
  have hfstinv : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (k : S₁.toSchPseudofunctor.obj b),
      (((twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} right bottom top left θ).inv.as.app b).toNatTrans.app k) = 𝟙 _ := by
    intro b k
    have key := Cat.Hom.hom_inv_id_toNatTrans_app
      (Pseudofunctor.StrongTrans.isoApp
        (twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} right bottom top left θ) b) k
    rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv,
      twoFibreProductLift_fstIso_hom_app] at key
    erw [Category.id_comp] at key
    exact key
  have hiso1 : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} top γ).obj b),
      (((lift₁.app b).toFunctor.obj x).iso.hom) = x.iso.inv := by
    intro b x
    rw [twoFibreProductLift_app_obj_iso_hom]
    change 𝟙 _ ≫ ((((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} top γ).symm ≪≫
      (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} top γ)
        (twoFibreProductLift_fstIso right bottom top left θ)).symm ≪≫
        (α_ _ _ _).symm).hom.as.app b).toNatTrans.app x) ≫ 𝟙 _ = x.iso.inv
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_inv,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.associator_inv_as_app,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app, hfstinv,
      Category.id_comp, Category.comp_id]
    change x.iso.inv ≫
      (((twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} right bottom top left θ).inv.as.app b).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} top γ).app b).toFunctor.obj x) ≫ 𝟙 _) =
      x.iso.inv
    rw [hfstinv]
    change x.iso.inv ≫ 𝟙 _ ≫ 𝟙 _ = x.iso.inv
    simp
  have hlift1 : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((lift₁.app b).toFunctor).IsEquivalence := by
    intro b
    haveI := heψ b
    haveI : ((lift₁.app b).toFunctor).Faithful := by
      refine ⟨fun {x y} φ ψ h => ?_⟩
      apply Limits.CategoricalPullback.hom_ext
      · exact Functor.map_injective (((twoFibreProductLift right bottom top left θ).app b).toFunctor)
          (congrArg (fun φ => φ.snd) h)
      · exact congrArg (fun φ => φ.fst) h
    haveI : ((lift₁.app b).toFunctor).Full := by
      refine ⟨fun {x y} ψ => ?_⟩
      let φfst := (((twoFibreProductLift right bottom top left θ).app b).toFunctor).preimage ψ.snd
      have hφfst : (((twoFibreProductLift right bottom top left θ).app b).toFunctor).map φfst =
          ψ.snd := Functor.map_preimage _ _
      have hw : (γ.app b).toFunctor.map ψ.fst ≫ y.iso.inv =
          x.iso.inv ≫ (top.app b).toFunctor.map φfst := by
        have h := ψ.w
        rw [hiso1 b x, hiso1 b y] at h
        have h2 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom).app b).toFunctor.map
            ψ.snd = (top.app b).toFunctor.map φfst := by
          rw [← hφfst]
          rfl
        rw [h2] at h
        exact h
      have hw' : (top.app b).toFunctor.map φfst ≫ y.iso.hom =
          x.iso.hom ≫ (γ.app b).toFunctor.map ψ.fst := by
        apply (cancel_epi x.iso.inv).mp
        erw [← Category.assoc x.iso.inv ((top.app b).toFunctor.map φfst) y.iso.hom, ← hw,
          ← Category.assoc x.iso.inv x.iso.hom ((γ.app b).toFunctor.map ψ.fst), Iso.inv_hom_id,
          Category.assoc, Iso.inv_hom_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      exact ⟨⟨φfst, ψ.fst, hw'⟩, Limits.CategoricalPullback.hom_ext rfl hφfst⟩
    haveI : ((lift₁.app b).toFunctor).EssSurj := by
      refine ⟨fun z => ?_⟩
      let a := (((twoFibreProductLift right bottom top left θ).app b).toFunctor).objPreimage z.snd
      let ε := (((twoFibreProductLift right bottom top left θ).app b).toFunctor).objObjPreimageIso z.snd
      let x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} top γ).obj b :=
        ⟨a, z.fst, (Limits.CategoricalPullback.π₁ _ _).mapIso ε ≪≫ z.iso.symm⟩
      refine ⟨x, ⟨Limits.CategoricalPullback.mkIso (Iso.refl _) ε ?_⟩⟩
      have hw : (γ.app b).toFunctor.map (𝟙 _) ≫ z.iso.hom =
          ((lift₁.app b).toFunctor.obj x).iso.hom ≫
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom).app b).toFunctor.map
              ε.hom := by
        rw [hiso1]
        show (γ.app b).toFunctor.map (𝟙 _) ≫ z.iso.hom =
          ((Limits.CategoricalPullback.π₁ _ _).mapIso ε ≪≫ z.iso.symm).inv ≫
            ((Limits.CategoricalPullback.π₁ _ _).mapIso ε).hom
        erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.trans_inv, Iso.symm_inv, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      exact hw
    exact {}
  let eNat : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((γ ≫ right).app b).toFunctor ≅ (lam.app b).toFunctor :=
    fun b => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cIso b)
  have hiso2 : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} bottom (γ ≫ right)).obj b),
      (((lift₂.app b).toFunctor.obj y).iso.hom) =
        y.iso.hom ≫ ((eNat b).app y.snd).hom := by
    intro b y
    rw [twoFibreProductLift_app_obj_iso_hom]
    change 𝟙 _ ≫ ((((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} bottom (γ ≫ right)) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} bottom (γ ≫ right))
        cIso).hom.as.app b).toNatTrans.app y) ≫ 𝟙 _ = _
    simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Category.id_comp, Category.comp_id]
    erw [Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    congr 1
    show (cIso.hom.as.app b).toNatTrans.app y.snd =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cIso b)).hom).app y.snd
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hlift2 : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((lift₂.app b).toFunctor).IsEquivalence := by
    intro b
    haveI : ((lift₂.app b).toFunctor).Faithful := by
      refine ⟨fun {x y} φ ψ h => ?_⟩
      apply Limits.CategoricalPullback.hom_ext
      · exact congrArg (fun φ => φ.fst) h
      · exact congrArg (fun φ => φ.snd) h
    haveI : ((lift₂.app b).toFunctor).Full := by
      refine ⟨fun {x y} ψ => ?_⟩
      have hψ := ψ.w
      have hnat := (eNat b).hom.naturality ψ.snd
      have hw : (bottom.app b).toFunctor.map ψ.fst ≫ y.iso.hom =
          x.iso.hom ≫ ((γ ≫ right).app b).toFunctor.map ψ.snd := by
        apply (cancel_mono ((eNat b).app y.snd).hom).mp
        erw [Category.assoc, ← hiso2 b y, hψ, hiso2 b x, Category.assoc, ← hnat, ← Category.assoc]
        rfl
      exact ⟨⟨ψ.fst, ψ.snd, hw⟩, Limits.CategoricalPullback.hom_ext rfl rfl⟩
    haveI : ((lift₂.app b).toFunctor).EssSurj := by
      refine ⟨fun z => ?_⟩
      let y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} bottom (γ ≫ right)).obj b :=
        ⟨z.fst, z.snd, z.iso ≪≫ ((eNat b).app z.snd).symm⟩
      refine ⟨y, ⟨Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
      have hw : (bottom.app b).toFunctor.map (𝟙 _) ≫ z.iso.hom =
          ((lift₂.app b).toFunctor.obj y).iso.hom ≫ (lam.app b).toFunctor.map (𝟙 _) := by
        rw [hiso2]
        show (bottom.app b).toFunctor.map (𝟙 _) ≫ z.iso.hom =
          (((z.iso ≪≫ ((eNat b).app z.snd).symm).hom ≫ ((eNat b).app z.snd).hom)) ≫
            (lam.app b).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
          Category.comp_id, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      exact hw
    exact {}
  have hΦ : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((Φ.app b).toFunctor).IsEquivalence := by
    intro b
    haveI := hlift1 b
    haveI := hlift2 b
    haveI : ((pasting.app b).toFunctor).IsEquivalence :=
      TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app right bottom γ b
    haveI : ((swap₁.app b).toFunctor).IsEquivalence :=
      TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app (γ ≫ right) bottom b
    exact inferInstanceAs (((lift₁.app b).toFunctor ⋙ (pasting.app b).toFunctor ⋙
      (swap₁.app b).toFunctor ⋙ (lift₂.app b).toFunctor).IsEquivalence)
  have transportFwd : ∀ (R : SpaceRep top γ) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) →
      ∃ (R' : SpaceRep bottom lam) (e' : yoneda.obj T ≅ R'.space),
        IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) ∧
        yoneda.preimage (e'.hom ≫ R'.toBase) = yoneda.preimage (e.hom ≫ R.toBase) := by
    intro R T e hfin
    let ηΦ : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        (TauCeti.Stack.twoFiberProduct.map top γ u ⋙ (Φ.app ⟨b'⟩).toFunctor) ≅
          ((Φ.app ⟨b⟩).toFunctor ⋙ TauCeti.Stack.twoFiberProduct.map bottom lam u) :=
      fun {b b'} u => Cat.Hom.toNatIso (Φ.naturality u.toLoc)
    refine ⟨{
      space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ (Φ.app ⟨b⟩).toFunctor
      isEquivalence := fun b =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) (hΦ ⟨b⟩)
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (ηΦ u) ≪≫
          (Functor.associator _ _ _).symm
    }, e, hfin, rfl⟩
  have hξ : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bottom lam u ⋙ ((Φ.app ⟨b'⟩).toFunctor).inv) ≅
        (((Φ.app ⟨b⟩).toFunctor).inv ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} top γ u) := by
    intro b b' u
    haveI := hΦ ⟨b⟩
    haveI := hΦ ⟨b'⟩
    let η : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} top γ u ⋙ (Φ.app ⟨b'⟩).toFunctor) ≅
        ((Φ.app ⟨b⟩).toFunctor ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} bottom lam u) :=
      Cat.Hom.toNatIso (Φ.naturality u.toLoc)
    let e := ((Φ.app ⟨b⟩).toFunctor).asEquivalence
    let e' := ((Φ.app ⟨b'⟩).toFunctor).asEquivalence
    exact
      Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm _) _ ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight η.symm _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e'.unitIso.symm ≪≫
      Functor.rightUnitor _
  haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, ((Φ.app b).toFunctor).IsEquivalence := hΦ
  have transportRev : ∀ (R₂ : SpaceRep bottom lam) (T : Scheme.{u}) (e : yoneda.obj T ≅ R₂.space),
      IsFinite (yoneda.preimage (e.hom ≫ R₂.toBase)) →
      ∃ (R₂' : SpaceRep top γ) (e' : yoneda.obj T ≅ R₂'.space),
        IsFinite (yoneda.preimage (e'.hom ≫ R₂'.toBase)) ∧
        yoneda.preimage (e'.hom ≫ R₂'.toBase) = yoneda.preimage (e.hom ≫ R₂.toBase) := by
    intro R₂ T e hfin
    let R₂' : SpaceRep top γ := {
      space := R₂.space
      isAlgebraicSpace := R₂.isAlgebraicSpace
      equiv := fun b => R₂.equiv b ⋙ ((Φ.app ⟨b⟩).toFunctor).inv
      isEquivalence := fun b =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R₂.isEquivalence b)
          (@Functor.isEquivalence_inv _ _ _ _ ((Φ.app ⟨b⟩).toFunctor) (hΦ ⟨b⟩))
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R₂.naturality u) _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R₂.equiv b) (hξ u) ≪≫
          (Functor.associator _ _ _).symm
    }
    have hbase : R₂'.toBase = R₂.toBase := by
      ext b x
      show R₂'.toBase.app b x = R₂.toBase.app b (x : R₂.space.obj b)
      rw [SpaceRep.toBase_app, SpaceRep.toBase_app]
      congr 1
      haveI := hΦ ⟨b⟩
      have h1 : (((Φ.app ⟨b⟩).toFunctor).obj
          (((Φ.app ⟨b⟩).toFunctor).inv.obj (R₂.objOf (x : R₂.space.obj b)))).snd =
          (R₂.objOf (x : R₂.space.obj b)).snd := by
        have h := ((Limits.CategoricalPullback.π₂ (bottom.app ⟨b⟩).toFunctor
          (lam.app ⟨b⟩).toFunctor).mapIso
          (((Φ.app ⟨b⟩).toFunctor).asEquivalence.counitIso.app
            (R₂.objOf (x : R₂.space.obj b)))).hom.eq
        exact congrArg ULift.up (congrArg Discrete.mk h)
      exact (hsndΦ ⟨b⟩ _).symm.trans h1
    refine ⟨R₂', e, ?_, ?_⟩
    · rw [hbase]; exact hfin
    · rw [hbase]
  classical
  by_cases hL : ∃ (R : SpaceRep top (t.vcomp top)) (T : Scheme.{u})
      (e : yoneda.obj T ≅ R.space), IsFinite (yoneda.preimage (e.hom ≫ R.toBase))
  · obtain ⟨R, T, e, hfin⟩ := hL
    obtain ⟨R', e', hfin', heq⟩ := transportFwd R T e hfin
    rw [finitePointFiberDegree_eq_of_finiteSpaceRep top (t.vcomp top) R T e hfin,
      finitePointFiberDegree_eq_of_finiteSpaceRep bottom ((t.vcomp left).vcomp bottom) R' T e' hfin',
      heq]
  · have hR : ¬∃ (R : SpaceRep bottom ((t.vcomp left).vcomp bottom)) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space), IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
      rintro ⟨R₂, T, e, hfin⟩
      obtain ⟨R₂', e', hfin', -⟩ := transportRev R₂ T e hfin
      exact hL ⟨R₂', T, e', hfin'⟩
    have hz1 : finitePointFiberDegree top (t.vcomp top) = 0 := by
      unfold finitePointFiberDegree
      rw [dif_neg hL]
    have hz2 : finitePointFiberDegree bottom ((t.vcomp left).vcomp bottom) = 0 := by
      unfold finitePointFiberDegree
      rw [dif_neg hR]
    rw [hz1, hz2]

end HodgeAtoms.Stack
