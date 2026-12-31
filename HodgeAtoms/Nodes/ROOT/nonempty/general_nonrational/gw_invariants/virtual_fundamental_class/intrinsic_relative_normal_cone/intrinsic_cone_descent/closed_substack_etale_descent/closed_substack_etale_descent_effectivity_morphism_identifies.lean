module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.morphism_identifies
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import Mathlib.AlgebraicGeometry.Sites.Etale
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g

set_option maxRecDepth 2048 in
/-- A closed immersion whose saturated image is the inverse image of a closed substack
is identified, uniquely over the target chart, with the second projection from the
2-fibre product of the substack inclusion with the chart projection. -/
@[blueprint "closed_substack_etale_descent_effectivity_morphism_identifies"]
theorem closedSubstack_etale_descent_effectivity_morphism_identifies
    {A W Z : StackInGroupoids.{u}}
    (a : A.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (ha : HodgeAtoms.Stack.IsClosedImmersion (X := A) (Y := W) a)
    (E : ClosedSubstack Z)
    (r : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (himage : saturatedImage a = inverseImage r E.objects) :
    let inclusion : ∀ {W : StackInGroupoids.{u}} (D : ClosedSubstack W),
        D.toStack.toSchPseudofunctor ⟶ W.toSchPseudofunctor := fun {W} D ↦
      let P : W.toSchPseudofunctor.ObjectProperty := D.objects
      letI : P.IsClosedUnderMapObj := D.isClosedUnderMapObj
      P.ι
    morphismIdentifies a (snd[inclusion E, r]) := by
  letI : E.objects.IsClosedUnderMapObj := E.isClosedUnderMapObj
  letI : E.objects.IsClosedUnderIsomorphisms := E.isClosedUnderIsomorphisms
  -- The inclusion of the closed substack, as a strong transformation of pseudofunctors.
  let incl : E.objects.fullsubcategory ⟶ Z.toSchPseudofunctor := E.objects.ι
  -- The second projection from the 2-fibre product.
  let b := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} incl r
  have hff_a : ∀ S : Scheme.{u},
      ((a.app ⟨Opposite.op S⟩).toFunctor).Faithful ∧
        ((a.app ⟨Opposite.op S⟩).toFunctor).Full :=
    fun S ↦ HodgeAtoms.Stack.isClosedImmersion_fibrewise_fullyFaithful a ha S
  have hmem : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.toSchPseudofunctor.obj b),
      E.objects.prop b (((a ≫ r).app b).toFunctor.obj x) := by
    intro b x
    have h1 : (saturatedImage a).prop b ((a.app b).toFunctor.obj x) :=
      saturatedImage_obj_mem a b x
    rw [himage] at h1
    exact h1
  let aE : A.toSchPseudofunctor ⟶ E.objects.fullsubcategory :=
    { app b := Cat.Hom.ofFunctor ((E.objects.prop b).lift ((a ≫ r).app b).toFunctor (hmem b))
      naturality f := Cat.Hom.isoMk
        (((E.objects.prop _).fullyFaithfulι.whiskeringRight _).preimageIso
          (Cat.Hom.toNatIso ((a ≫ r).naturality f)))
      naturality_naturality := by
        intro u v f g η
        ext x
        apply (E.objects.prop _).fullyFaithfulι.map_injective
        exact congrArg (fun α ↦ α.toNatTrans.app x) ((a ≫ r).naturality_naturality η)
      naturality_id := by
        intro u
        ext x
        apply (E.objects.prop _).fullyFaithfulι.map_injective
        exact congrArg (fun α ↦ α.toNatTrans.app x) ((a ≫ r).naturality_id u)
      naturality_comp := by
        intro u v w f g
        ext x
        apply (E.objects.prop _).fullyFaithfulι.map_injective
        exact congrArg (fun α ↦ α.toNatTrans.app x) ((a ≫ r).naturality_comp f g) }
  have hnat : ∀ {u v : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : u ⟶ v)
      (x : A.toSchPseudofunctor.obj u),
      ((aE ≫ incl).naturality f).hom.toNatTrans.app x =
        ((a ≫ r).naturality f).hom.toNatTrans.app x := by
    intro u v f x
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    simp only [aE, incl]
    erw [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.whiskeringRight_preimage_app,
      Functor.FullyFaithful.map_preimage, Cat.Hom.toNatIso_hom]
    erw [CategoryTheory.Category.comp_id]
  have hnatmod : ∀ {u v : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : u ⟶ v),
      ((a ≫ r).naturality f).hom = ((aE ≫ incl).naturality f).hom := by
    intro u v f
    ext x
    exact (hnat f x).symm
  have hnatiso : ∀ {u v : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : u ⟶ v),
      A.toSchPseudofunctor.map f ◁ (Iso.refl ((aE ≫ incl).app v)).hom ≫
          ((a ≫ r).naturality f).hom =
        ((aE ≫ incl).naturality f).hom ≫
          (Iso.refl ((aE ≫ incl).app u)).hom ▷ Z.toSchPseudofunctor.map f := by
    intro u v f
    erw [hnatmod f]
    ext x
    have hwL : (A.toSchPseudofunctor.map f ◁
        (Iso.refl ((aE ≫ incl).app v)).hom).toNatTrans.app x = 𝟙 _ := by
      simp
    have hwR : ((Iso.refl ((aE ≫ incl).app u)).hom ▷
        Z.toSchPseudofunctor.map f).toNatTrans.app x = 𝟙 _ := by
      simp
    erw [Cat.Hom₂.comp_app]
    simp only [Cat.Hom₂.comp_app]
    erw [hwL, hwR]
    erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  let eiso : aE ≫ incl ≅ a ≫ r :=
    Pseudofunctor.StrongTrans.isoMk (fun b ↦ Iso.refl _) hnatiso
  have heiso_hom_app : ∀ (v : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : A.toSchPseudofunctor.obj v),
      (eiso.hom.as.app v).toNatTrans.app x = 𝟙 _ := by
    intro v x
    simp only [eiso]
    erw [Pseudofunctor.StrongTrans.isoMk_hom_as_app (η := aE ≫ incl) (θ := a ≫ r)
      (fun b ↦ Iso.refl _) _ v]
    simp only [Iso.refl_hom, Cat.Hom₂.id_app]
    exact Eq.refl _
  let f : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} incl r :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} incl r aE a eiso
  have hf_snd : f ≫ b ≅ a :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} incl r aE a eiso
  have hf_equiv : ∀ v : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((f.app v).toFunctor).IsEquivalence := by
    intro v
    obtain ⟨⟨S⟩⟩ := v
    haveI : ((a.app ⟨op S⟩).toFunctor).Faithful := (hff_a S).1
    haveI : ((a.app ⟨op S⟩).toFunctor).Full := (hff_a S).2
    haveI : ((incl.app ⟨op S⟩).toFunctor).Faithful :=
      (E.objects.prop ⟨op S⟩).fullyFaithfulι.faithful
    have hfaith : ((f.app ⟨op S⟩).toFunctor).Faithful := by
      refine ⟨?_⟩
      intro X Y φ ψ h
      apply (a.app ⟨op S⟩).toFunctor.map_injective
      have hsnd := congrArg (fun m ↦ m.snd) h
      exact hsnd
    have hiso : ∀ x : A.toSchPseudofunctor.obj ⟨op S⟩,
        ((f.app ⟨op S⟩).toFunctor.obj x).iso.hom = 𝟙 _ :=
      fun x ↦ heiso_hom_app _ x
    have hfull : ((f.app ⟨op S⟩).toFunctor).Full := by
      refine ⟨?_⟩
      intro X Y ψ
      obtain ⟨φ, hφ⟩ := (a.app ⟨op S⟩).toFunctor.map_surjective ψ.snd
      refine ⟨φ, ?_⟩
      have hnatφ : ((aE ≫ incl).app ⟨op S⟩).toFunctor.map φ =
          ((a ≫ r).app ⟨op S⟩).toFunctor.map φ := by
        have h := (eiso.hom.as.app ⟨op S⟩).toNatTrans.naturality φ
        erw [heiso_hom_app, heiso_hom_app] at h
        erw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at h
        exact h
      have hψ : (incl.app ⟨op S⟩).toFunctor.map ψ.fst =
          (r.app ⟨op S⟩).toFunctor.map ψ.snd := by
        have hw := ψ.w
        erw [hiso Y, hiso X] at hw
        erw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hw
        exact hw
      apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · apply (incl.app ⟨op S⟩).toFunctor.map_injective
        show ((aE ≫ incl).app ⟨op S⟩).toFunctor.map φ =
          (incl.app ⟨op S⟩).toFunctor.map ψ.fst
        rw [hnatφ]
        show (r.app ⟨op S⟩).toFunctor.map ((a.app ⟨op S⟩).toFunctor.map φ) =
          (incl.app ⟨op S⟩).toFunctor.map ψ.fst
        rw [hφ]
        exact hψ.symm
      · exact hφ
    have hess : ((f.app ⟨op S⟩).toFunctor).EssSurj := by
      refine ⟨?_⟩
      intro Y
      have hEr : E.objects.prop ⟨op S⟩ ((r.app ⟨op S⟩).toFunctor.obj Y.snd) :=
        ObjectProperty.IsClosedUnderIsomorphisms.of_iso Y.iso Y.fst.property
      have hsat : (saturatedImage a).prop ⟨op S⟩ Y.snd := by
        have h2 : (inverseImage r E.objects).prop ⟨op S⟩ Y.snd := hEr
        rw [← himage] at h2
        exact h2
      rw [saturatedImage_prop_iff] at hsat
      obtain ⟨x, ⟨α⟩⟩ := hsat
      let βZ : ((incl.app ⟨op S⟩).toFunctor.obj ((aE.app ⟨op S⟩).toFunctor.obj x)) ≅
          ((incl.app ⟨op S⟩).toFunctor.obj Y.fst) :=
        (r.app ⟨op S⟩).toFunctor.mapIso α ≪≫ Y.iso.symm
      let fstIso : ((aE.app ⟨op S⟩).toFunctor.obj x) ≅ Y.fst :=
        (E.objects.prop ⟨op S⟩).fullyFaithfulι.preimageIso βZ
      have hw1 : ((incl.app ⟨op S⟩).toFunctor.map fstIso.hom) ≫ Y.iso.hom =
          (r.app ⟨op S⟩).toFunctor.map α.hom := by
        have hpre : (incl.app ⟨op S⟩).toFunctor.map fstIso.hom = βZ.hom := by
          simp only [fstIso, incl]
          erw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
        rw [hpre]
        simp only [βZ]
        erw [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom,
          CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.comp_id]
        exact Eq.refl _
      refine ⟨x, ⟨CategoryTheory.Limits.CategoricalPullback.mkIso fstIso α ?_⟩⟩
      erw [hw1, hiso x, CategoryTheory.Category.id_comp]
      exact Eq.refl _
    haveI := hfaith
    haveI := hfull
    haveI := hess
    exact {}
  have hgoal : morphismIdentifies a b := by
    haveI : ∀ v : LocallyDiscrete Scheme.{u}ᵒᵖ, ((f.app v).toFunctor).IsEquivalence :=
      hf_equiv
    let e0 : Bicategory.Equivalence A.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} incl r) :=
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence f
    apply (morphismIdentifies_iff a b).mpr
    refine ⟨⟨e0, ⟨?_⟩⟩, ?_⟩
    · simpa [e0, Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] using hf_snd
    · intro e₁ e₂ θ₁ θ₂
      let fstproj := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} incl r
      let isoFP := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} incl r
      let e2iso : e₁.hom ≫ b ≅ e₂.hom ≫ b := θ₁ ≪≫ θ₂.symm
      let Eincl : (e₁.hom ≫ fstproj) ≫ incl ≅ (e₂.hom ≫ fstproj) ≫ incl :=
        α_ e₁.hom fstproj incl ≪≫ whiskerLeftIso e₁.hom isoFP ≪≫
          (α_ e₁.hom b r).symm ≪≫ whiskerRightIso e2iso r ≪≫ α_ e₂.hom b r ≪≫
          whiskerLeftIso e₂.hom isoFP.symm ≪≫ (α_ e₂.hom fstproj incl).symm
      have hff_incl : ∀ v : LocallyDiscrete Scheme.{u}ᵒᵖ,
          ((incl.app v).toFunctor).Full ∧ ((incl.app v).toFunctor).Faithful :=
        fun v ↦ ⟨(E.objects.prop v).fullyFaithfulι.full,
          (E.objects.prop v).fullyFaithfulι.faithful⟩
      obtain ⟨e1iso, he1⟩ := exists_iso_lift_of_fibrewiseFF incl hff_incl Eincl
      have hw : e1iso.hom ▷ incl ≫ (α_ e₂.hom fstproj incl).hom ≫
            e₂.hom ◁ isoFP.hom ≫ (α_ e₂.hom b r).inv =
          (α_ e₁.hom fstproj incl).hom ≫ e₁.hom ◁ isoFP.hom ≫
            (α_ e₁.hom b r).inv ≫ e2iso.hom ▷ r := by
        rw [he1]
        simp only [Eincl, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
          Iso.inv_hom_id_assoc, Iso.hom_inv_id,
          Bicategory.whiskerLeft_inv_hom_assoc,
          CategoryTheory.Category.comp_id]
      let ηdef : e₁.hom ≅ e₂.hom :=
        TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} incl r e1iso e2iso hw
      have hcompat : ∀ {K : SchPseudofunctor.{u}} {φ ψ : K ⟶
            TauCeti.Stack.twoFiberProduct.{u + 1, u} incl r} (m : φ ⟶ ψ),
          (m ▷ fstproj) ▷ incl ≫ (α_ ψ fstproj incl).hom ≫ ψ ◁ isoFP.hom ≫
              (α_ ψ b r).inv =
            (α_ φ fstproj incl).hom ≫ φ ◁ isoFP.hom ≫ (α_ φ b r).inv ≫ (m ▷ b) ▷ r := by
        intro K φ ψ m
        have h := Bicategory.whisker_exchange m isoFP.hom
        rw [Bicategory.whiskerRight_comp, Bicategory.whiskerRight_comp] at h
        have h2 := congrArg
          (fun t ↦ (α_ φ fstproj incl).hom ≫ t ≫ (α_ ψ b r).inv) h
        simp only [Category.assoc, Iso.hom_inv_id_assoc,
          Iso.hom_inv_id, CategoryTheory.Category.comp_id,
          fstproj, b, isoFP] at h2
        exact h2.symm
      have hsnd : ∀ η₁ : e₁.hom ≅ e₂.hom, whiskerRightIso η₁ b ≪≫ θ₂ = θ₁ →
          η₁.hom ▷ b = e2iso.hom := by
        intro η₁ hη₁
        have h := congrArg Iso.hom hη₁
        simp only [Bicategory.whiskerRightIso_hom, Iso.trans_hom] at h
        have he2 : e2iso.hom = θ₁.hom ≫ θ₂.inv := by simp [e2iso]
        rw [he2, ← h, Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id]
      have hincl_inj : ∀ {C : SchPseudofunctor.{u}} {F G : C ⟶ E.objects.fullsubcategory}
          {m n : F ⟶ G}, m ▷ incl = n ▷ incl → m = n := by
        intro C F G m n hmn
        ext v k
        haveI : ((incl.app v).toFunctor).Faithful :=
          (E.objects.prop v).fullyFaithfulι.faithful
        apply (incl.app v).toFunctor.map_injective
        have h := congrArg (fun t ↦ (t.as.app v).toNatTrans.app k) hmn
        exact h
      refine ⟨ηdef, ?_, ?_⟩
      · apply Iso.ext
        simp [ηdef, e2iso, b]
      · intro η₁ hη₁
        apply Iso.ext
        apply TauCeti.Stack.twoFiberProduct.hom_ext
        · have hfstdef : (ηdef.hom ▷ fstproj) ▷ incl = Eincl.hom := by
            have h1 : ηdef.hom ▷ fstproj = e1iso.hom := by simp [ηdef, fstproj]
            rw [h1]
            exact he1
          apply hincl_inj
          erw [hfstdef]
          have hc := hcompat η₁.hom
          rw [hsnd η₁ hη₁] at hc
          haveI : IsIso (e₂.hom ◁ isoFP.hom) :=
            (whiskerLeftIso e₂.hom isoFP).isIso_hom
          apply (cancel_mono ((α_ e₂.hom fstproj incl).hom ≫ e₂.hom ◁ isoFP.hom ≫
            (α_ e₂.hom b r).inv)).mp
          rw [← he1]
          exact hc.trans hw.symm
        · rw [hsnd η₁ hη₁]
          simp [ηdef, b]
  exact hgoal

end HodgeAtoms.IntrinsicConeDescent
