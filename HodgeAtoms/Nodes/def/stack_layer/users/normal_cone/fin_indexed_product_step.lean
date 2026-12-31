module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.indexed_relative_two_fibre_product_data
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.alg_space_scheme_two_fibre_product
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

/-! # One more factor in a Fin-indexed relative 2-fibre product -/

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport of a 2-fibre product along an equivalence of the left factor compatible with the
map to the base. -/
theorem twoFibreProductLeftEquiv
    {F F' G H : SchPseudofunctor.{u}} (f : F ⟶ G) (f' : F' ⟶ G) (h : H ⟶ G)
    (e : Bicategory.Equivalence F F') (hf : e.hom ≫ f' ≅ f) :
    ∃ (eTrans : Bicategory.Equivalence
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f h) (TauCeti.Stack.twoFiberProduct.{u + 1, u} f' h))
      (fstCompat : eTrans.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' h ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h ≫ e.hom)
      (sndCompat : eTrans.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' h ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h),
      (Bicategory.associator eTrans.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' h) f' ≪≫
        Bicategory.whiskerLeftIso eTrans.hom (twoFibreProductComm.{u, u + 1} f' h) ≪≫
        (Bicategory.associator eTrans.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' h) h).symm ≪≫
        Bicategory.whiskerRightIso sndCompat h) =
      (Bicategory.whiskerRightIso fstCompat f' ≪≫
        Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) e.hom f' ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) hf ≪≫
        twoFibreProductComm.{u, u + 1} f h) := by
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h
  let comm := twoFibreProductComm.{u, u + 1} f h
  let fst' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' h
  let snd' := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' h
  let comm' := twoFibreProductComm.{u, u + 1} f' h
  let θFwd : (fst ≫ e.hom) ≫ f' ≅ snd ≫ h :=
    Bicategory.associator fst e.hom f' ≪≫
      Bicategory.whiskerLeftIso fst hf ≪≫ comm
  obtain ⟨fwd, fstCompat, sndCompat, hFwd⟩ :=
    (twoFibreProduct_universal.{u, u + 1} f' h (TauCeti.Stack.twoFiberProduct.{u + 1, u} f h)).1
      (fst ≫ e.hom) snd θFwd
  have hIsEquiv : ∀ b, (fwd.app b).toFunctor.IsEquivalence := by
    intro ⟨b⟩
    have he : (e.hom.app ⟨b⟩).toFunctor.IsEquivalence := by
      let η := Iso.mk (e.unit.hom.as.app ⟨b⟩) (e.unit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) e.unit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) e.unit.inv_hom_id)
      let ε := Iso.mk (e.counit.hom.as.app ⟨b⟩) (e.counit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) e.counit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) e.counit.inv_hom_id)
      exact Functor.IsEquivalence.mk' (e.inv.app ⟨b⟩).toFunctor
        (by simpa using CategoryTheory.Cat.Hom.toNatIso η)
        (by simpa using CategoryTheory.Cat.Hom.toNatIso ε)
    let eF : ((fwd ≫ fst').app ⟨b⟩).toFunctor ≅ ((fst ≫ e.hom).app ⟨b⟩).toFunctor :=
      Cat.Hom.toNatIso
        (Iso.mk (fstCompat.hom.as.app ⟨b⟩) (fstCompat.inv.as.app ⟨b⟩)
          (congrArg (fun z => z.as.app ⟨b⟩) fstCompat.hom_inv_id)
          (congrArg (fun z => z.as.app ⟨b⟩) fstCompat.inv_hom_id))
    let eS : ((fwd ≫ snd').app ⟨b⟩).toFunctor ≅ (snd.app ⟨b⟩).toFunctor :=
      Cat.Hom.toNatIso
        (Iso.mk (sndCompat.hom.as.app ⟨b⟩) (sndCompat.inv.as.app ⟨b⟩)
          (congrArg (fun z => z.as.app ⟨b⟩) sndCompat.hom_inv_id)
          (congrArg (fun z => z.as.app ⟨b⟩) sndCompat.inv_hom_id))
    let eHf : ((e.hom ≫ f').app ⟨b⟩).toFunctor ≅ (f.app ⟨b⟩).toFunctor :=
      Cat.Hom.toNatIso
        (Iso.mk (hf.hom.as.app ⟨b⟩) (hf.inv.as.app ⟨b⟩)
          (congrArg (fun z => z.as.app ⟨b⟩) hf.hom_inv_id)
          (congrArg (fun z => z.as.app ⟨b⟩) hf.inv_hom_id))
    have hFwdApp : ∀ x,
        (f'.app ⟨b⟩).toFunctor.map (eF.hom.app x) ≫
          eHf.hom.app x.fst ≫ x.iso.hom =
        ((fwd.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ (h.app ⟨b⟩).toFunctor.map (eS.hom.app x) := by
      intro x
      have h1 := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app x) hFwd
      have hl : ((fstCompat.hom ▷ f' ≫ θFwd.hom).as.app ⟨b⟩).toNatTrans.app x =
          (f'.app ⟨b⟩).toFunctor.map (eF.hom.app x) ≫ eHf.hom.app x.fst ≫ x.iso.hom := by
        change (f'.app ⟨b⟩).toFunctor.map ((fstCompat.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          (𝟙 _ ≫ (hf.hom.as.app ⟨b⟩).toNatTrans.app x.fst ≫ x.iso.hom) = _
        simp [eF, eHf]
      have hr : (((α_ fwd fst' f').hom ≫ fwd ◁ comm'.hom ≫
            (α_ fwd snd' h).inv ≫ sndCompat.hom ▷ h).as.app ⟨b⟩).toNatTrans.app x =
          ((fwd.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ (h.app ⟨b⟩).toFunctor.map (eS.hom.app x) := by
        change 𝟙 _ ≫ ((fwd.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
          (h.app ⟨b⟩).toFunctor.map ((sndCompat.hom.as.app ⟨b⟩).toNatTrans.app x) = _
        simp [eS]
      exact hl.symm.trans (h1.trans hr)
    have hFaithful : (fwd.app ⟨b⟩).toFunctor.Faithful := by
      constructor
      intro x y φ₁ φ₂ hφ
      apply CategoricalPullback.hom_ext
      · apply (e.hom.app ⟨b⟩).toFunctor.map_injective
        have h1 := eF.hom.naturality φ₁
        have h2 := eF.hom.naturality φ₂
        have heq : ((fwd.app ⟨b⟩).toFunctor.map φ₁).fst = ((fwd.app ⟨b⟩).toFunctor.map φ₂).fst :=
          congrArg CategoricalPullback.Hom.fst hφ
        change ((fwd.app ⟨b⟩).toFunctor.map φ₁).fst ≫ eF.hom.app y =
          eF.hom.app x ≫ (e.hom.app ⟨b⟩).toFunctor.map φ₁.fst at h1
        change ((fwd.app ⟨b⟩).toFunctor.map φ₂).fst ≫ eF.hom.app y =
          eF.hom.app x ≫ (e.hom.app ⟨b⟩).toFunctor.map φ₂.fst at h2
        rw [heq] at h1
        exact (cancel_epi (eF.hom.app x)).1 (h1.symm.trans h2)
      · have h1 := eS.hom.naturality φ₁
        have h2 := eS.hom.naturality φ₂
        have heq : ((fwd.app ⟨b⟩).toFunctor.map φ₁).snd = ((fwd.app ⟨b⟩).toFunctor.map φ₂).snd :=
          congrArg CategoricalPullback.Hom.snd hφ
        change ((fwd.app ⟨b⟩).toFunctor.map φ₁).snd ≫ eS.hom.app y =
          eS.hom.app x ≫ φ₁.snd at h1
        change ((fwd.app ⟨b⟩).toFunctor.map φ₂).snd ≫ eS.hom.app y =
          eS.hom.app x ≫ φ₂.snd at h2
        rw [heq] at h1
        exact (cancel_epi (eS.hom.app x)).1 (h1.symm.trans h2)
    have hFull : (fwd.app ⟨b⟩).toFunctor.Full := by
      constructor
      intro x y ψ
      let p : x.fst ⟶ y.fst :=
        (e.hom.app ⟨b⟩).toFunctor.preimage (eF.inv.app x ≫ ψ.fst ≫ eF.hom.app y)
      let q : x.snd ⟶ y.snd := eS.inv.app x ≫ ψ.snd ≫ eS.hom.app y
      have hp : (e.hom.app ⟨b⟩).toFunctor.map p = eF.inv.app x ≫ ψ.fst ≫ eF.hom.app y :=
        (e.hom.app ⟨b⟩).toFunctor.map_preimage _
      have hw : (f.app ⟨b⟩).toFunctor.map p ≫ y.iso.hom =
          x.iso.hom ≫ (h.app ⟨b⟩).toFunctor.map q := by
        have hnat := eHf.hom.naturality p
        change (f'.app ⟨b⟩).toFunctor.map ((e.hom.app ⟨b⟩).toFunctor.map p) ≫ eHf.hom.app y.fst =
          eHf.hom.app x.fst ≫ (f.app ⟨b⟩).toFunctor.map p at hnat
        apply (cancel_epi (eHf.hom.app x.fst)).1
        rw [← Category.assoc, ← hnat, hp]
        have hfx := hFwdApp x
        have hfy := hFwdApp y
        have hψw := ψ.w
        apply (cancel_epi ((f'.app ⟨b⟩).toFunctor.map (eF.hom.app x))).1
        have hcancel : (f'.app ⟨b⟩).toFunctor.map (eF.hom.app x) ≫
            (f'.app ⟨b⟩).toFunctor.map (eF.inv.app x ≫ ψ.fst ≫ eF.hom.app y) =
            (f'.app ⟨b⟩).toFunctor.map ψ.fst ≫ (f'.app ⟨b⟩).toFunctor.map (eF.hom.app y) :=
          (Functor.map_comp _ _ _).symm.trans
            (by erw [eF.hom_inv_id_app_assoc]; exact Functor.map_comp _ _ _)
        erw [Category.assoc, ← Category.assoc ((f'.app ⟨b⟩).toFunctor.map (eF.hom.app x)),
          hcancel, Category.assoc, hfy, ← Category.assoc, hψw]
        have hScancel : (h.app ⟨b⟩).toFunctor.map (eS.hom.app x) ≫ (h.app ⟨b⟩).toFunctor.map q =
            (h.app ⟨b⟩).toFunctor.map ψ.snd ≫ (h.app ⟨b⟩).toFunctor.map (eS.hom.app y) :=
          (Functor.map_comp _ _ _).symm.trans
            (by dsimp only [q]; erw [eS.hom_inv_id_app_assoc]; exact Functor.map_comp _ _ _)
        erw [Category.assoc, ← hScancel, ← Category.assoc, ← hfx, Category.assoc, Category.assoc]
        rfl
      refine ⟨⟨p, q, hw⟩, ?_⟩
      apply CategoricalPullback.hom_ext
      · have h1 := eF.hom.naturality (⟨p, q, hw⟩ : x ⟶ y)
        change ((fwd.app ⟨b⟩).toFunctor.map ⟨p, q, hw⟩).fst ≫ eF.hom.app y =
          eF.hom.app x ≫ (e.hom.app ⟨b⟩).toFunctor.map p at h1
        erw [hp, eF.hom_inv_id_app_assoc] at h1
        exact (cancel_mono (eF.hom.app y)).1 h1
      · have h2 := eS.hom.naturality (⟨p, q, hw⟩ : x ⟶ y)
        change ((fwd.app ⟨b⟩).toFunctor.map ⟨p, q, hw⟩).snd ≫ eS.hom.app y =
          eS.hom.app x ≫ q at h2
        dsimp only [q] at h2
        erw [eS.hom_inv_id_app_assoc] at h2
        exact (cancel_mono (eS.hom.app y)).1 h2
    have hEssSurj : (fwd.app ⟨b⟩).toFunctor.EssSurj := by
      constructor
      intro z
      let a := (e.hom.app ⟨b⟩).toFunctor.objPreimage z.fst
      let αa : (e.hom.app ⟨b⟩).toFunctor.obj a ≅ z.fst :=
        (e.hom.app ⟨b⟩).toFunctor.objObjPreimageIso z.fst
      let x : CategoricalPullback (f.app ⟨b⟩).toFunctor (h.app ⟨b⟩).toFunctor :=
        ⟨a, z.snd, (eHf.app a).symm ≪≫ (f'.app ⟨b⟩).toFunctor.mapIso αa ≪≫ z.iso⟩
      refine ⟨x, ⟨CategoricalPullback.mkIso ((eF.app x) ≪≫ αa) (eS.app x) ?_⟩⟩
      change (f'.app ⟨b⟩).toFunctor.map (eF.hom.app x ≫ αa.hom) ≫ z.iso.hom =
        ((fwd.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ (h.app ⟨b⟩).toFunctor.map (eS.hom.app x)
      erw [← hFwdApp x]
      erw [Functor.map_comp, Category.assoc]
      change (f'.app ⟨b⟩).toFunctor.map (eF.hom.app x) ≫
          (f'.app ⟨b⟩).toFunctor.map αa.hom ≫ z.iso.hom =
        (f'.app ⟨b⟩).toFunctor.map (eF.hom.app x) ≫
          eHf.hom.app a ≫ (eHf.inv.app a ≫ (f'.app ⟨b⟩).toFunctor.map αa.hom ≫ z.iso.hom)
      erw [eHf.hom_inv_id_app_assoc]
      rfl
    exact {}
  refine ⟨fwd.equivalenceOfIsEquivalence, fstCompat, sndCompat, ?_⟩
  apply Iso.ext
  change (α_ fwd fst' f').hom ≫ ((fwd ◁ comm'.hom) ≫
      ((α_ fwd snd' h).inv ≫ sndCompat.hom ▷ h)) =
    fstCompat.hom ▷ f' ≫ θFwd.hom
  simpa only [Category.assoc] using hFwd.symm

/-- Coherence assembly for one inductive step of a Fin-indexed relative 2-fibre product,
abstracted away from `indexedRelativeTwoFibreProductData`. -/
theorem finIndexedProductStepAssemble
    {S : StackInGroupoids.{u}} {Z : SchPseudofunctor.{u}}
    (p : Z ⟶ S.toSchPseudofunctor)
    {T : Scheme.{u}} (gLast : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {X' : AlgSpace.{u}} (q' : (ofAlgSpace X').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e' : Bicategory.Equivalence Z (ofAlgSpace X').toSchPseudofunctor)
    (baseCompat' : e'.hom ≫ q' ≅ p)
    {X : AlgSpace.{u}}
    (eBin : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} q' gLast)
      (ofAlgSpace X).toSchPseudofunctor) :
    let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p gLast
    let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p gLast
    let comm := twoFibreProductComm.{u, u + 1} p gLast
    ∃ (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      (e : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} p gLast)
        (ofAlgSpace X).toSchPseudofunctor)
      (baseCompat : e.hom ≫ q ≅ fst ≫ p),
      (∃ (πLast : (ofAlgSpace X).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
          (cohLast : πLast ≫ gLast ≅ q)
          (projCompatLast : e.hom ≫ πLast ≅ snd),
          (Bicategory.whiskerRightIso projCompatLast gLast ≪≫ comm.symm) =
            Bicategory.associator e.hom πLast gLast ≪≫
              Bicategory.whiskerLeftIso e.hom cohLast ≪≫ baseCompat) ∧
      (∀ (U : Scheme.{u}) (gU : (schemeStack U).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
          (πZ : Z ⟶ (schemeStack U).toSchPseudofunctor) (cohZ : πZ ≫ gU ≅ p)
          (πX' : (ofAlgSpace X').toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
          (cohX' : πX' ≫ gU ≅ q') (projCompat' : e'.hom ≫ πX' ≅ πZ),
          (Bicategory.whiskerRightIso projCompat' gU ≪≫ cohZ) =
            Bicategory.associator e'.hom πX' gU ≪≫
              Bicategory.whiskerLeftIso e'.hom cohX' ≪≫ baseCompat' →
          ∃ (πX : (ofAlgSpace X).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
            (cohX : πX ≫ gU ≅ q)
            (projCompat : e.hom ≫ πX ≅ fst ≫ πZ),
            (Bicategory.whiskerRightIso projCompat gU ≪≫
              (Bicategory.associator fst πZ gU ≪≫ Bicategory.whiskerLeftIso fst cohZ)) =
              Bicategory.associator e.hom πX gU ≪≫
                Bicategory.whiskerLeftIso e.hom cohX ≪≫ baseCompat) := by
  intro fst snd comm
  let fst' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q' gLast
  let snd' := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q' gLast
  let comm' := twoFibreProductComm.{u, u + 1} q' gLast
  obtain ⟨eTrans, fstCompat, sndCompat, hTransCoh⟩ :=
    twoFibreProductLeftEquiv p q' gLast e' baseCompat'
  let e : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} p gLast)
      (ofAlgSpace X).toSchPseudofunctor := eTrans.trans eBin
  let p1 : (ofAlgSpace X).toSchPseudofunctor ⟶ (ofAlgSpace X').toSchPseudofunctor :=
    eBin.inv ≫ fst'
  let p2 : (ofAlgSpace X).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    eBin.inv ≫ snd'
  let q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor := p1 ≫ q'
  let cancelBin : ∀ {W : SchPseudofunctor.{u}} (u : TauCeti.Stack.twoFiberProduct.{u + 1, u} q' gLast ⟶ W),
      e.hom ≫ (eBin.inv ≫ u) ≅ eTrans.hom ≫ u := fun u =>
    Bicategory.associator eTrans.hom eBin.hom (eBin.inv ≫ u) ≪≫
      Bicategory.whiskerLeftIso eTrans.hom
        ((Bicategory.associator eBin.hom eBin.inv u).symm ≪≫
          Bicategory.whiskerRightIso eBin.unit.symm u ≪≫
          Bicategory.leftUnitor u)
  let ep1 : e.hom ≫ p1 ≅ fst ≫ e'.hom := cancelBin fst' ≪≫ fstCompat
  let baseCompat : e.hom ≫ q ≅ fst ≫ p :=
    (Bicategory.associator e.hom p1 q').symm ≪≫
      Bicategory.whiskerRightIso ep1 q' ≪≫
      Bicategory.associator fst e'.hom q' ≪≫
      Bicategory.whiskerLeftIso fst baseCompat'
  refine ⟨q, e, baseCompat, ?_, ?_⟩
  · refine ⟨p2,
      Bicategory.associator eBin.inv snd' gLast ≪≫
        Bicategory.whiskerLeftIso eBin.inv comm'.symm ≪≫
        (Bicategory.associator eBin.inv fst' q').symm,
      cancelBin snd' ≪≫ sndCompat, ?_⟩
    apply Iso.ext
    ext ⟨b⟩ x
    have hT := congrArg (fun I => (I.hom.as.app ⟨b⟩).toNatTrans.app x) hTransCoh
    have hη := (comm'.inv.as.app ⟨b⟩).toNatTrans.naturality
      ((eBin.unit.inv.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x))
    have hTsimp :
        (comm'.hom.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x) ≫
          (gLast.app ⟨b⟩).toFunctor.map ((sndCompat.hom.as.app ⟨b⟩).toNatTrans.app x) =
        (q'.app ⟨b⟩).toFunctor.map ((fstCompat.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          (baseCompat'.hom.as.app ⟨b⟩).toNatTrans.app x.fst ≫
          (comm.hom.as.app ⟨b⟩).toNatTrans.app x := by
      change (𝟙 _ ≫ (comm'.hom.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x) ≫
          𝟙 _ ≫ (gLast.app ⟨b⟩).toFunctor.map ((sndCompat.hom.as.app ⟨b⟩).toNatTrans.app x)) =
        (q'.app ⟨b⟩).toFunctor.map ((fstCompat.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          𝟙 _ ≫ (baseCompat'.hom.as.app ⟨b⟩).toNatTrans.app x.fst ≫
          (comm.hom.as.app ⟨b⟩).toNatTrans.app x at hT
      erw [Category.id_comp, Category.id_comp, Category.id_comp] at hT
      exact hT
    have hT' :
        (gLast.app ⟨b⟩).toFunctor.map ((sndCompat.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          (comm.inv.as.app ⟨b⟩).toNatTrans.app x =
        (comm'.inv.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x) ≫
          (q'.app ⟨b⟩).toFunctor.map ((fstCompat.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          (baseCompat'.hom.as.app ⟨b⟩).toNatTrans.app x.fst := by
      have hc1 : (comm'.inv.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x) ≫
          (comm'.hom.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x) = 𝟙 _ :=
        congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x))
          comm'.inv_hom_id
      have hc2 : (comm.hom.as.app ⟨b⟩).toNatTrans.app x ≫
          (comm.inv.as.app ⟨b⟩).toNatTrans.app x = 𝟙 _ :=
        congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app x) comm.hom_inv_id
      have h1 := congrArg (fun t =>
        (comm'.inv.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x) ≫
          t ≫ (comm.inv.as.app ⟨b⟩).toNatTrans.app x) hTsimp
      erw [Category.assoc, Category.assoc, Category.assoc,
        reassoc_of% hc1, hc2, Category.comp_id] at h1
      exact h1
    change (gLast.app ⟨b⟩).toFunctor.map
        ((𝟙 _ ≫ 𝟙 _ ≫ (snd'.app ⟨b⟩).toFunctor.map
          ((eBin.unit.inv.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x)) ≫
          𝟙 _) ≫ (sndCompat.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
        (comm.inv.as.app ⟨b⟩).toNatTrans.app x =
      𝟙 _ ≫ (𝟙 _ ≫ (comm'.inv.as.app ⟨b⟩).toNatTrans.app
        (((eBin.inv.app ⟨b⟩).toFunctor.obj ((eBin.hom.app ⟨b⟩).toFunctor.obj
          ((eTrans.hom.app ⟨b⟩).toFunctor.obj x)))) ≫ 𝟙 _) ≫
        (𝟙 _ ≫ (q'.app ⟨b⟩).toFunctor.map
          ((𝟙 _ ≫ 𝟙 _ ≫ (fst'.app ⟨b⟩).toFunctor.map
            ((eBin.unit.inv.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x)) ≫
            𝟙 _) ≫ (fstCompat.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          𝟙 _ ≫ (baseCompat'.hom.as.app ⟨b⟩).toNatTrans.app x.fst)
    have hη' :
        (gLast.app ⟨b⟩).toFunctor.map ((snd'.app ⟨b⟩).toFunctor.map
          ((eBin.unit.inv.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x))) ≫
          (comm'.inv.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x) =
        (comm'.inv.as.app ⟨b⟩).toNatTrans.app
          ((eBin.inv.app ⟨b⟩).toFunctor.obj ((eBin.hom.app ⟨b⟩).toFunctor.obj
            ((eTrans.hom.app ⟨b⟩).toFunctor.obj x))) ≫
          (q'.app ⟨b⟩).toFunctor.map ((fst'.app ⟨b⟩).toFunctor.map
            ((eBin.unit.inv.as.app ⟨b⟩).toNatTrans.app ((eTrans.hom.app ⟨b⟩).toFunctor.obj x))) :=
      hη
    erw [Category.id_comp, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.id_comp,
      Functor.map_comp, Functor.map_comp, Category.assoc,
      hT', ← Category.assoc, ← Category.assoc, hη', Category.assoc, Category.assoc, Category.assoc]
    rfl
  · intro U gU πZ cohZ πX' cohX' projCompat' hcoh'
    refine ⟨p1 ≫ πX',
      Bicategory.associator p1 πX' gU ≪≫ Bicategory.whiskerLeftIso p1 cohX',
      (Bicategory.associator e.hom p1 πX').symm ≪≫
        Bicategory.whiskerRightIso ep1 πX' ≪≫
        Bicategory.associator fst e'.hom πX' ≪≫
        Bicategory.whiskerLeftIso fst projCompat',
      ?_⟩
    apply Iso.ext
    ext ⟨b⟩ x
    have hC := congrArg (fun I => (I.hom.as.app ⟨b⟩).toNatTrans.app x.fst) hcoh'
    have hCsimp :
        (gU.app ⟨b⟩).toFunctor.map ((projCompat'.hom.as.app ⟨b⟩).toNatTrans.app x.fst) ≫
          (cohZ.hom.as.app ⟨b⟩).toNatTrans.app x.fst =
        (cohX'.hom.as.app ⟨b⟩).toNatTrans.app ((e'.hom.app ⟨b⟩).toFunctor.obj x.fst) ≫
          (baseCompat'.hom.as.app ⟨b⟩).toNatTrans.app x.fst := by
      change (gU.app ⟨b⟩).toFunctor.map
          ((projCompat'.hom.as.app ⟨b⟩).toNatTrans.app x.fst) ≫
          (cohZ.hom.as.app ⟨b⟩).toNatTrans.app x.fst =
        𝟙 _ ≫ (cohX'.hom.as.app ⟨b⟩).toNatTrans.app ((e'.hom.app ⟨b⟩).toFunctor.obj x.fst) ≫
          (baseCompat'.hom.as.app ⟨b⟩).toNatTrans.app x.fst at hC
      erw [Category.id_comp] at hC
      exact hC
    have hnat := (cohX'.hom.as.app ⟨b⟩).toNatTrans.naturality
      ((ep1.hom.as.app ⟨b⟩).toNatTrans.app x)
    change (gU.app ⟨b⟩).toFunctor.map
        (𝟙 _ ≫ (πX'.app ⟨b⟩).toFunctor.map ((ep1.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          𝟙 _ ≫ (projCompat'.hom.as.app ⟨b⟩).toNatTrans.app x.fst) ≫
        (𝟙 _ ≫ (cohZ.hom.as.app ⟨b⟩).toNatTrans.app x.fst) =
      𝟙 _ ≫ (𝟙 _ ≫ (cohX'.hom.as.app ⟨b⟩).toNatTrans.app ((p1.app ⟨b⟩).toFunctor.obj
        ((e.hom.app ⟨b⟩).toFunctor.obj x))) ≫
        (𝟙 _ ≫ (q'.app ⟨b⟩).toFunctor.map ((ep1.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          𝟙 _ ≫ (baseCompat'.hom.as.app ⟨b⟩).toNatTrans.app x.fst)
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.id_comp, Category.id_comp, Category.id_comp,
      Functor.map_comp, Category.assoc, hCsimp, ← Category.assoc, hnat, Category.assoc]
    rfl

/-- Inductive step for Fin-indexed products: given a representation of the product of the first
`m + 1` schemes `Q ∘ Fin.castSucc` over an algebraic stack `S`, the product of all `m + 2`
schemes `Q` is again represented by an algebraic space, compatibly with its map to `S` and
every projection. The new factor is adjoined by the binary product of the representing
algebraic space with `h_{Q (Fin.last (m + 1))}` over `S` (which is representable for tests from
schemes, with smooth projections, and descends to the stack). -/
@[blueprint "def.stack_layer.users.normal_cone.fin_indexed_product_step"]
theorem finIndexedProductStep
    (S : StackInGroupoids.{u}) (hS : IsAlgebraicStack S)
    (m : ℕ) (Q : Fin (m + 2) → Scheme.{u})
    (g : ∀ j, (schemeStack (Q j)).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hg : ∀ j, IsRepresentableWith (HoldsViaSome @Smooth) (g j))
    (hrep :
      let data' := indexedRelativeTwoFibreProductData m (Equiv.refl _)
        S.toSchPseudofunctor (fun j => Q j.castSucc) (fun j => g j.castSucc)
      ∃ (X : AlgSpace.{u}) (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
        (e : Bicategory.Equivalence data'.1 (ofAlgSpace X).toSchPseudofunctor)
        (baseCompat : e.hom ≫ q ≅ data'.2.1),
        ∀ j,
          ∃ (πX : (ofAlgSpace X).toSchPseudofunctor ⟶ (schemeStack (Q j.castSucc)).toSchPseudofunctor)
            (cohX : πX ≫ g j.castSucc ≅ q)
            (projCompat : e.hom ≫ πX ≅ (data'.2.2 j).1),
            (Bicategory.whiskerRightIso projCompat (g j.castSucc) ≪≫ (data'.2.2 j).2) =
              Bicategory.associator e.hom πX (g j.castSucc) ≪≫
                Bicategory.whiskerLeftIso e.hom cohX ≪≫ baseCompat) :
    let data := indexedRelativeTwoFibreProductData (m + 1) (Equiv.refl _)
      S.toSchPseudofunctor Q g
    ∃ (X : AlgSpace.{u}) (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      (e : Bicategory.Equivalence data.1 (ofAlgSpace X).toSchPseudofunctor)
      (baseCompat : e.hom ≫ q ≅ data.2.1),
      ∀ j,
        ∃ (πX : (ofAlgSpace X).toSchPseudofunctor ⟶ (schemeStack (Q j)).toSchPseudofunctor)
          (cohX : πX ≫ g j ≅ q)
          (projCompat : e.hom ≫ πX ≅ (data.2.2 j).1),
          (Bicategory.whiskerRightIso projCompat (g j) ≪≫ (data.2.2 j).2) =
            Bicategory.associator e.hom πX (g j) ≪≫
              Bicategory.whiskerLeftIso e.hom cohX ≪≫ baseCompat := by
  intro data
  let data' := indexedRelativeTwoFibreProductData m (Equiv.refl _)
    S.toSchPseudofunctor (fun j => Q j.castSucc) (fun j => g j.castSucc)
  obtain ⟨X', q', e', baseCompat', hproj'⟩ := hrep
  let gLast := g (Fin.last (m + 1))
  obtain ⟨X, ⟨eBin⟩⟩ :=
    algSpaceSchemeTwoFibreProduct S hS q' gLast _ (hg (Fin.last (m + 1)))
  obtain ⟨q, e, baseCompat, hLastStep, hCastStep⟩ :=
    finIndexedProductStepAssemble data'.2.1 gLast q' e' baseCompat' eBin
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} data'.2.1 gLast
  have hSec : data.2.2 = Fin.lastCases
      (motive := fun j => Σ π : data.1 ⟶ (schemeStack (Q j)).toSchPseudofunctor,
        π ≫ g j ≅ data.2.1)
      ⟨TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} data'.2.1 gLast,
        (twoFibreProductComm.{u, u + 1} data'.2.1 gLast).symm⟩
      (fun k => ⟨fst ≫ (data'.2.2 k).1,
        Bicategory.associator fst (data'.2.2 k).1 (g k.castSucc) ≪≫
          Bicategory.whiskerLeftIso fst (data'.2.2 k).2⟩) := rfl
  refine ⟨X, q, e, baseCompat, ?_⟩
  rw [hSec]
  refine Fin.lastCases ?_ (fun k => ?_)
  · rw [Fin.lastCases_last]
    exact hLastStep
  · rw [Fin.lastCases_castSucc]
    obtain ⟨πX', cohX', projCompat', hcoh'⟩ := hproj' k
    exact hCastStep (Q k.castSucc) (g k.castSucc) (data'.2.2 k).1 (data'.2.2 k).2
      πX' cohX' projCompat' hcoh'

end HodgeAtoms.Stack
