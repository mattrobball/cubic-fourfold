module
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.coherent_summands
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api

public noncomputable section

open CategoryTheory Opposite Limits
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w t

set_option backward.isDefEq.respectTransparency false in
private theorem coherentSummands_square
    {C : Type u} [Category.{v} C] {S : C}
    {F M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w,t}}
    (α : F.StrongTrans M)
    (σ γ : (sliceExtension F).StrongTrans (sliceExtension M))
    (h : ∀ (R : C) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      (σ.app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x) =
        SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x))
    (bc : CoherentSummands α σ h) (m : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension F) (G := sliceExtension M)) γ σ)
    {T R : C} (f : T ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    let p : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let cell := fun (U : C) (k : U ⟶ S) (z : F.obj ⟨op (Over.mk k)⟩) =>
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op U⟩)).app
        (SliceExtension.mk k z) ≪≫ eqToIso (h U k z)
    (γ.naturalityObjIso f.op.toLoc (SliceExtension.mk g x)).hom ≫
        ((sliceExtension M).map f.op.toLoc).toFunctor.map (cell R g x).hom =
      (cell T (f ≫ g) ((F.map p.op.toLoc).toFunctor.obj x)).hom ≫
        (inclFibre (F := M) T (f ≫ g)).map (α.naturalityObjIso p.op.toLoc x).hom := by
  intro p cell
  obtain ⟨hf, hb⟩ := (coherentSummands_iff α σ h).1 bc
  have hn := congrArg Iso.hom ((summandStrictBaseChange_iff.mp hb) T R f g x)
  let W := ((sliceExtension M).map f.op.toLoc).toFunctor
  let y := (F.map p.op.toLoc).toFunctor.obj x
  have hs : (σ.naturalityObjIso f.op.toLoc (SliceExtension.mk g x)).hom ≫
        W.map (eqToHom (h R g x)) =
      eqToHom (h T (f ≫ g) y) ≫
        (inclFibre (F := M) T (f ≫ g)).map (α.naturalityObjIso p.op.toLoc x).hom := by
    rw [eqToHom_map]
    apply (cancel_epi (eqToHom (h T (f ≫ g) y).symm)).1
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact hn
  have hm := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom
    m.hom f.op.toLoc (SliceExtension.mk g x)
  dsimp only [cell, Iso.trans_hom, eqToIso.hom]
  simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rw [Functor.map_comp, ← Category.assoc]
  let k := (m.hom.as.app ⟨op T⟩).toNatTrans.app
    (((sliceExtension F).map f.op.toLoc).toFunctor.obj (SliceExtension.mk g x))
  exact (congrArg (fun z => z ≫ W.map (eqToHom (h R g x))) hm.symm).trans
    ((Category.assoc k _ _).trans ((congrArg (fun z => k ≫ z) hs).trans
      (Category.assoc k _ _).symm))

private theorem pasteSummandSquares
    {A B : Type*} [Category A] [Category B] (W : A ⥤ B)
    {a b c d : A} {a' b' c' d' : B}
    (l : a ≅ b) (r : d ≅ c) (i : b ≅ c)
    (l' : a' ≅ b') (r' : d' ≅ c') (i' : b' ≅ c')
    (s : a' ≅ W.obj a) (t : d' ≅ W.obj d)
    (p : b' ≅ W.obj b) (q : c' ≅ W.obj c)
    (hl : s.hom ≫ W.map l.hom = l'.hom ≫ p.hom)
    (hr : t.hom ≫ W.map r.hom = r'.hom ≫ q.hom)
    (hi : i'.hom = p.hom ≫ W.map i.hom ≫ q.inv) :
    s.hom ≫ W.map (l.hom ≫ i.hom ≫ r.inv) ≫ t.inv =
      l'.hom ≫ i'.hom ≫ r'.inv := by
  have h : W.map r.inv ≫ t.inv = q.inv ≫ r'.inv := by
    have hi' : t ≪≫ W.mapIso r = r' ≪≫ q := Iso.ext hr
    exact congrArg Iso.inv hi'
  simp only [Functor.map_comp, Category.assoc, hi]
  rw [← Category.assoc, hl]
  simp only [Category.assoc, h]

set_option backward.isDefEq.respectTransparency false in
private theorem summandPullInclMap
    {C : Type u} [Category.{v} C] {S : C}
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w,t}}
    {T R : C} (f : T ⟶ R) (g : R ⟶ S)
    {y y' : H.obj ⟨op (Over.mk g)⟩} (u : y ⟶ y') :
    ((sliceExtension H).map f.op.toLoc).toFunctor.map ((inclFibre R g).map u) =
      (inclFibre T (f ≫ g)).map
        (((H.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc)).toFunctor.map u) := by
  have h := isoP_hom_inducedPull_inclMap (F := H)
    (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) u
  simp only [isoP_homMk_hom, Over.homMk_left, Category.id_comp] at h
  refine h.trans ?_
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem summandMiddleSquare
    {C : Type 1} [Category.{0} C] {S : C}
    {F G M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    (α : F.StrongTrans M) (β : G.StrongTrans M)
    {T R : C} (f : T ⟶ R) (g : R ⟶ S)
    (x : (TauCeti.Stack.twoFiberProduct.{0,1} α β).obj ⟨op (Over.mk g)⟩) :
    ((inclFibre (F := M) T (f ≫ g)).mapIso
      (TauCeti.Stack.twoFiberProduct.mapIso.{0,1} α β
        (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op x)).hom =
    ((inclFibre (F := M) T (f ≫ g)).mapIso
      (α.naturalityObjIso
        (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc x.fst)).hom ≫
    (((sliceExtension M).map f.op.toLoc).toFunctor.map
      (((inclFibre (F := M) R g).mapIso x.iso).hom)) ≫
    (((inclFibre (F := M) T (f ≫ g)).mapIso
      (β.naturalityObjIso
        (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc x.snd))).inv := by
  have hpull := summandPullInclMap (H := M) f g x.iso.hom
  simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom,
    Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    Pseudofunctor.StrongTrans.naturalityObjIso_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, hpull]

private theorem compNaturalityObjIsoHom
    {C : Type u} [Category.{v} C]
    {D E H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,t}}
    (η : D.StrongTrans E) (θ : E.StrongTrans H)
    {T R : C} (f : T ⟶ R) (Z : D.obj ⟨op R⟩) :
    ((η.vcomp θ).naturalityObjIso f.op.toLoc Z).hom =
      (θ.app ⟨op T⟩).toFunctor.map ((η.naturalityObjIso f.op.toLoc Z).hom) ≫
        (θ.naturalityObjIso f.op.toLoc ((η.app ⟨op R⟩).toFunctor.obj Z)).hom := by
  simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
  exact Pseudofunctor.StrongTrans.comp_naturality_hom_app η θ f.op.toLoc Z

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the lifted pullback object with the pullback of the lift. -/
@[blueprint "HodgeAtoms.Stack.summandLiftBaseChange"]
theorem summandLiftBaseChange
    {C : Type 1} [Category.{0} C] {S : C}
    {F G M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    {A : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1,1}}
    (α : F.StrongTrans M) (β : G.StrongTrans M)
    (ρ : (sliceExtension F).StrongTrans A)
    (a : A.StrongTrans (sliceExtension M))
    (b : (sliceExtension G).StrongTrans (sliceExtension M))
    (σ : (sliceExtension F).StrongTrans (sliceExtension M))
    (τ : (sliceExtension G).StrongTrans (sliceExtension M))
    (hσ : ∀ (R : C) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      (σ.app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x) =
        SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x))
    (hτ : ∀ (R : C) (g : R ⟶ S) (x : G.obj ⟨op (Over.mk g)⟩),
      (τ.app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x) =
        SliceExtension.mk g ((β.app ⟨op (Over.mk g)⟩).toFunctor.obj x))
    (bcσ : CoherentSummands α σ hσ) (bcτ : CoherentSummands β τ hτ)
    (m : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension F) (G := sliceExtension M)) (ρ.vcomp a) σ)
    (n : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension G) (G := sliceExtension M)) τ b)
    {T R : C} (f : T ⟶ R) (g : R ⟶ S)
    (x : (TauCeti.Stack.twoFiberProduct.{0,1} α β).obj ⟨op (Over.mk g)⟩) :
    let P := TauCeti.Stack.twoFiberProduct.{0,1} α β
    let Q := TauCeti.Stack.twoFiberProduct.{0,1} a b
    let p : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let lift := fun (U : C) (k : U ⟶ S) (z : P.obj ⟨op (Over.mk k)⟩) =>
      (show Q.obj ⟨op U⟩ from
        ⟨(ρ.app ⟨op U⟩).toFunctor.obj (SliceExtension.mk k z.fst), SliceExtension.mk k z.snd,
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op U⟩)).app
            (SliceExtension.mk k z.fst) ≪≫ eqToIso (hσ U k z.fst) ≪≫
          (inclFibre (F := M) U k).mapIso z.iso ≪≫ (eqToIso (hτ U k z.snd)).symm ≪≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp n ⟨op U⟩)).app
            (SliceExtension.mk k z.snd)⟩)
    Nonempty (lift T (f ≫ g) ((P.map p.op.toLoc).toFunctor.obj x) ≅
      (Q.map f.op.toLoc).toFunctor.obj (lift R g x)) := by
  intro P Q p lift
  have hl :
      ((ρ.vcomp a).naturalityObjIso f.op.toLoc (SliceExtension.mk g x.fst)).hom ≫
        (((sliceExtension M).map f.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op R⟩)).app
              (SliceExtension.mk g x.fst) ≪≫ eqToIso (hσ R g x.fst)).hom)) =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op T⟩)).app
          (SliceExtension.mk (f ≫ g) ((F.map p.op.toLoc).toFunctor.obj x.fst)) ≪≫
        eqToIso (hσ T (f ≫ g) ((F.map p.op.toLoc).toFunctor.obj x.fst)))).hom ≫
        (inclFibre (F := M) T (f ≫ g)).map
          (α.naturalityObjIso p.op.toLoc x.fst).hom :=
    coherentSummands_square α σ (ρ.vcomp a) hσ bcσ m f g x.fst
  have hr :
      (b.naturalityObjIso f.op.toLoc (SliceExtension.mk g x.snd)).hom ≫
        (((sliceExtension M).map f.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp n.symm ⟨op R⟩)).app
              (SliceExtension.mk g x.snd) ≪≫ eqToIso (hτ R g x.snd)).hom)) =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp n.symm ⟨op T⟩)).app
          (SliceExtension.mk (f ≫ g) ((G.map p.op.toLoc).toFunctor.obj x.snd)) ≪≫
        eqToIso (hτ T (f ≫ g) ((G.map p.op.toLoc).toFunctor.obj x.snd)))).hom ≫
        (inclFibre (F := M) T (f ≫ g)).map
          (β.naturalityObjIso p.op.toLoc x.snd).hom :=
    coherentSummands_square β τ b hτ bcτ n.symm f g x.snd
  have hi := summandMiddleSquare α β f g x
  have hpaste := pasteSummandSquares ((sliceExtension M).map f.op.toLoc).toFunctor
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op R⟩)).app
        (SliceExtension.mk g x.fst) ≪≫ eqToIso (hσ R g x.fst))
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp n.symm ⟨op R⟩)).app
        (SliceExtension.mk g x.snd) ≪≫ eqToIso (hτ R g x.snd))
    ((inclFibre (F := M) R g).mapIso x.iso)
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op T⟩)).app
        (SliceExtension.mk (f ≫ g) ((F.map p.op.toLoc).toFunctor.obj x.fst)) ≪≫
      eqToIso (hσ T (f ≫ g) ((F.map p.op.toLoc).toFunctor.obj x.fst)))
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp n.symm ⟨op T⟩)).app
        (SliceExtension.mk (f ≫ g) ((G.map p.op.toLoc).toFunctor.obj x.snd)) ≪≫
      eqToIso (hτ T (f ≫ g) ((G.map p.op.toLoc).toFunctor.obj x.snd)))
    ((inclFibre (F := M) T (f ≫ g)).mapIso
      (TauCeti.Stack.twoFiberProduct.mapIso.{0,1} α β p.op x))
    ((ρ.vcomp a).naturalityObjIso f.op.toLoc (SliceExtension.mk g x.fst))
    (b.naturalityObjIso f.op.toLoc (SliceExtension.mk g x.snd))
    ((inclFibre (F := M) T (f ≫ g)).mapIso (α.naturalityObjIso p.op.toLoc x.fst))
    ((inclFibre (F := M) T (f ≫ g)).mapIso (β.naturalityObjIso p.op.toLoc x.snd))
    hl hr hi
  have hRiso :
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op R⟩)).app
            (SliceExtension.mk g x.fst) ≪≫ eqToIso (hσ R g x.fst)) ≪≫
        ((inclFibre (F := M) R g).mapIso x.iso) ≪≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp n.symm ⟨op R⟩)).app
            (SliceExtension.mk g x.snd) ≪≫ eqToIso (hτ R g x.snd))).symm) =
      (lift R g x).iso := by
    apply Iso.ext
    dsimp only [lift]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom,
      eqToIso.inv, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom,
      Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, Category.assoc]
  have hR' :
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op R⟩)).app
            (SliceExtension.mk g x.fst) ≪≫ eqToIso (hσ R g x.fst)).hom ≫
        ((inclFibre (F := M) R g).mapIso x.iso).hom ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp n.symm ⟨op R⟩)).app
            (SliceExtension.mk g x.snd) ≪≫ eqToIso (hτ R g x.snd))).inv) =
      (lift R g x).iso.hom := by
    rw [← hRiso]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hTiso :
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op T⟩)).app
            (SliceExtension.mk (f ≫ g) ((F.map p.op.toLoc).toFunctor.obj x.fst)) ≪≫
          eqToIso (hσ T (f ≫ g) ((F.map p.op.toLoc).toFunctor.obj x.fst))) ≪≫
        ((inclFibre (F := M) T (f ≫ g)).mapIso
          (TauCeti.Stack.twoFiberProduct.mapIso.{0,1} α β p.op x)) ≪≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp n.symm ⟨op T⟩)).app
            (SliceExtension.mk (f ≫ g) ((G.map p.op.toLoc).toFunctor.obj x.snd)) ≪≫
          eqToIso (hτ T (f ≫ g) ((G.map p.op.toLoc).toFunctor.obj x.snd)))).symm) =
      (lift T (f ≫ g) ((P.map p.op.toLoc).toFunctor.obj x)).iso := by
    apply Iso.ext
    dsimp only [lift, P]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom,
      eqToIso.inv, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom,
      Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, Category.assoc,
      TauCeti.Stack.twoFiberProduct.map_obj_iso']
    rfl
  have hT' :
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op T⟩)).app
            (SliceExtension.mk (f ≫ g) ((F.map p.op.toLoc).toFunctor.obj x.fst)) ≪≫
          eqToIso (hσ T (f ≫ g) ((F.map p.op.toLoc).toFunctor.obj x.fst)))).hom ≫
        ((inclFibre (F := M) T (f ≫ g)).mapIso
          (TauCeti.Stack.twoFiberProduct.mapIso.{0,1} α β p.op x)).hom ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp n.symm ⟨op T⟩)).app
            (SliceExtension.mk (f ≫ g) ((G.map p.op.toLoc).toFunctor.obj x.snd)) ≪≫
          eqToIso (hτ T (f ≫ g) ((G.map p.op.toLoc).toFunctor.obj x.snd)))).inv =
      (lift T (f ≫ g) ((P.map p.op.toLoc).toFunctor.obj x)).iso.hom := by
    rw [← hTiso]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hcomp := compNaturalityObjIsoHom ρ a f (SliceExtension.mk g x.fst)
  rw [hR', hT', hcomp] at hpaste
  simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    Pseudofunctor.StrongTrans.naturalityObjIso_inv, Category.assoc] at hpaste
  refine ⟨CategoricalPullback.mkIso
    (ρ.naturalityObjIso f.op.toLoc (SliceExtension.mk g x.fst)) (Iso.refl _) ?_⟩
  show (a.app ⟨op T⟩).toFunctor.map
        (ρ.naturalityObjIso f.op.toLoc (SliceExtension.mk g x.fst)).hom ≫
      (TauCeti.Stack.twoFiberProduct.mapIso.{0,1} a b f.op (lift R g x)).hom =
    (lift T (f ≫ g) ((P.map p.op.toLoc).toFunctor.obj x)).iso.hom ≫
      (b.app ⟨op T⟩).toFunctor.map (𝟙 _)
  simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom,
    Pseudofunctor.StrongTrans.naturalityObjIso_hom]
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact hpaste

end HodgeAtoms.Stack
