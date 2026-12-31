module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}}
  {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
  (U₁ U₂ : AlgebraicSpaceEtaleObject X P)
  (T : Scheme.{u}) (t : yoneda.obj T ⟶ U₁.V.obj)
  (R : SpaceRep U₂.v
    (HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v))

/-- The structure isomorphism of the restricted object equals the inverse of the second-chart
base-change isomorphism. -/
@[blueprint "chart_fibre_fst_scheme_basechange_nat_hiso"]
theorem chartFibreFst_schemeBaseChangeNat_hiso {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
    (x : R.space.obj b) :
    let qB : CategoricalPullback (U₁.v.app ⟨b⟩).toFunctor (U₂.v.app ⟨b⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk (t.app b (R.toBase.app b x))),
        ULift.up (Discrete.mk (pt (U₂.V.obj)
          ((R.equiv b).obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst)),
        ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.symm⟩
    let q' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v w).obj qB
    let y := R.space.map w x
    let s' := (R.equiv b').obj
      (show ULift.{u + 1} (Discrete (R.space.obj b')) from ⟨⟨y⟩⟩)
    q'.iso.hom ≍ s'.iso.inv := by
  -- reuse the point identities from chartFibreFst_schemeBaseChangeNat
  let qB : CategoricalPullback (U₁.v.app ⟨b⟩).toFunctor (U₂.v.app ⟨b⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk (t.app b (R.toBase.app b x))),
      ULift.up (Discrete.mk (pt (U₂.V.obj)
        ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst)),
      ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.symm⟩
  let q' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v w).obj qB
  let y := R.space.map w x
  let s' := (R.equiv b').obj (show ULift.{u + 1} (Discrete (R.space.obj b')) from ⟨⟨y⟩⟩)
  have hfst : q'.fst.down = Discrete.mk (t.app b' (R.toBase.app b' (R.space.map w x))) := by
    have happ : (U₁.V.obj).map w.unop.op (t.app b (R.toBase.app b x)) =
        t.app b' ((yoneda.obj T).map w.unop.op (R.toBase.app b x)) := by
      simpa using (NatTrans.naturality_apply t w (R.toBase.app b x)).symm
    change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v w).obj qB).fst.down = _
    simp only [TauCeti.Stack.twoFiberProduct.map]
    show Discrete.mk (pt (U₁.V.obj) (((CategoryTheory.Pseudofunctor.ofPresheaf (U₁.V.obj)).map w.toLoc).toFunctor.obj
      (show (Pseudofunctor.ofPresheaf (U₁.V.obj)).obj ⟨b⟩ from (⟨Discrete.mk (t.app b (R.toBase.app b x))⟩)))) = _
    rw [show w.toLoc = (Quiver.Hom.op w.unop).toLoc from rfl, pt_map]
    have hyon : R.toBase.app b' (R.space.map w x) = (yoneda.obj T).map w.unop.op (R.toBase.app b x) :=
      NatTrans.naturality_apply R.toBase w x
    exact congrArg Discrete.mk (happ.trans (congrArg (t.app b') hyon.symm))
  have hsnd : q'.snd.down = Discrete.mk (pt (U₂.V.obj) ((R.equiv b').obj
        (show ULift.{u + 1} (Discrete (R.space.obj b')) from ⟨⟨R.space.map w x⟩⟩)).fst) := by
    change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v w).obj qB).snd.down = _
    simp only [TauCeti.Stack.twoFiberProduct.map]
    show Discrete.mk (pt (U₂.V.obj) (((CategoryTheory.Pseudofunctor.ofPresheaf (U₂.V.obj)).map w.toLoc).toFunctor.obj
      (show (Pseudofunctor.ofPresheaf (U₂.V.obj)).obj ⟨b⟩ from
        (⟨Discrete.mk (pt (U₂.V.obj) ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst)⟩)))) = _
    rw [show w.toLoc = (Quiver.Hom.op w.unop).toLoc from rfl, pt_map]
    have hn := (R.naturality w).hom.app (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)
    have hleg := hom_eq U₂.V.obj hn.fst
    have hL : pt U₂.V.obj ((((Pseudofunctor.ofPresheaf R.space).map w.toLoc).toFunctor ⋙ R.equiv b').obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst =
        pt U₂.V.obj ((R.equiv b').obj (show ULift.{u + 1} (Discrete (R.space.obj b')) from ⟨⟨R.space.map w x⟩⟩)).fst := by rfl
    rw [hL] at hleg
    exact congrArg Discrete.mk hleg.symm
  let s : CategoricalPullback (U₂.v.app ⟨b⟩).toFunctor
      ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b⟩).toFunctor :=
    (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)
  let r : CategoricalPullback (U₂.v.app ⟨b'⟩).toFunctor
      ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b'⟩).toFunctor :=
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₂.v
      (HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v) w).obj s
  let hn := (R.naturality w).hom.app (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)
  have h_fst : s'.fst = r.fst := by
    have h1 := hom_eq U₂.V.obj hn.fst
    have ha : pt U₂.V.obj s'.fst = pt U₂.V.obj
        ((((Pseudofunctor.ofPresheaf R.space).map w.toLoc).toFunctor ⋙ R.equiv b').obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst := rfl
    have hb : pt U₂.V.obj (((R.equiv b) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₂.v
          (HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v) w).obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst = pt U₂.V.obj r.fst := rfl
    have hpt : pt U₂.V.obj s'.fst = pt U₂.V.obj r.fst := ha.trans (h1.trans hb)
    show ULift.up (Discrete.mk (pt U₂.V.obj s'.fst)) = ULift.up (Discrete.mk (pt U₂.V.obj r.fst))
    rw [hpt]
  have h_snd : s'.snd = r.snd := by
    have h2 := hom_eq (yoneda.obj T) hn.snd
    have ha : pt (yoneda.obj T) s'.snd = pt (yoneda.obj T)
        ((((Pseudofunctor.ofPresheaf R.space).map w.toLoc).toFunctor ⋙ R.equiv b').obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).snd := rfl
    have hb : pt (yoneda.obj T) (((R.equiv b) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₂.v
          (HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v) w).obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).snd = pt (yoneda.obj T) r.snd := rfl
    have hpt : pt (yoneda.obj T) s'.snd = pt (yoneda.obj T) r.snd := ha.trans (h2.trans hb)
    show ULift.up (Discrete.mk (pt (yoneda.obj T) s'.snd)) = ULift.up (Discrete.mk (pt (yoneda.obj T) r.snd))
    rw [hpt]
  have hX1_q : (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).obj q'.fst.down =
      (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).obj (Discrete.mk (t.app b' (R.toBase.app b' (R.space.map w x)))) :=
    congrArg ((CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).obj) hfst
  have hX2_q : (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor).obj q'.snd.down =
      (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor).obj (Discrete.mk (pt (U₂.V.obj)
        ((R.equiv b').obj (show ULift.{u + 1} (Discrete (R.space.obj b')) from ⟨⟨R.space.map w x⟩⟩)).fst)) :=
    congrArg ((CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor).obj) hsnd
  have hn' : s' ⟶ r := hn
  have hX1 : (U₂.v.app ⟨b'⟩).toFunctor.obj s'.fst = (U₂.v.app ⟨b'⟩).toFunctor.obj r.fst :=
    congrArg _ h_fst
  have hX2 : ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b'⟩).toFunctor.obj s'.snd =
      ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b'⟩).toFunctor.obj r.snd :=
    congrArg _ h_snd
  have e1 : (U₂.v.app ⟨b'⟩).toFunctor.map hn'.fst = CategoryTheory.eqToHom hX1 := by
    have h_eq : hn'.fst = CategoryTheory.eqToHom h_fst := Discrete.hom_eq
    have step := CategoryTheory.eqToHom_map (U₂.v.app ⟨b'⟩).toFunctor h_fst
    calc (U₂.v.app ⟨b'⟩).toFunctor.map hn'.fst = (U₂.v.app ⟨b'⟩).toFunctor.map (CategoryTheory.eqToHom h_fst) := congrArg _ h_eq
      _ = CategoryTheory.eqToHom hX1 := step
  have e2 : ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b'⟩).toFunctor.map hn'.snd =
      CategoryTheory.eqToHom hX2 := by
    have h_eq : hn'.snd = CategoryTheory.eqToHom h_snd := Discrete.hom_eq
    have step := CategoryTheory.eqToHom_map ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b'⟩).toFunctor h_snd
    calc ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b'⟩).toFunctor.map hn'.snd =
        ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b'⟩).toFunctor.map (CategoryTheory.eqToHom h_snd) := congrArg _ h_eq
      _ = CategoryTheory.eqToHom hX2 := step
  have hw : CategoryTheory.eqToHom hX1 ≫ r.iso.hom = s'.iso.hom ≫ CategoryTheory.eqToHom hX2 := by
    have h := hn'.w
    rw [e1, e2] at h
    exact h
  have key : s'.iso.hom = CategoryTheory.eqToHom hX1 ≫ r.iso.hom ≫ CategoryTheory.eqToHom hX2.symm := by
    have h_left : (s'.iso.hom ≫ CategoryTheory.eqToHom hX2) ≫ CategoryTheory.eqToHom hX2.symm = s'.iso.hom := by
      calc (s'.iso.hom ≫ CategoryTheory.eqToHom hX2) ≫ CategoryTheory.eqToHom hX2.symm
          = s'.iso.hom ≫ (CategoryTheory.eqToHom hX2 ≫ CategoryTheory.eqToHom hX2.symm) := Category.assoc _ _ _
        _ = s'.iso.hom ≫ (𝟙 _) := by rw [CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl]
        _ = s'.iso.hom := Category.comp_id _
    have h_mid : (s'.iso.hom ≫ CategoryTheory.eqToHom hX2) ≫ CategoryTheory.eqToHom hX2.symm =
        (CategoryTheory.eqToHom hX1 ≫ r.iso.hom) ≫ CategoryTheory.eqToHom hX2.symm := by
      rw [hw]
    calc s'.iso.hom = (s'.iso.hom ≫ CategoryTheory.eqToHom hX2) ≫ CategoryTheory.eqToHom hX2.symm := h_left.symm
      _ = (CategoryTheory.eqToHom hX1 ≫ r.iso.hom) ≫ CategoryTheory.eqToHom hX2.symm := h_mid
      _ = CategoryTheory.eqToHom hX1 ≫ r.iso.hom ≫ CategoryTheory.eqToHom hX2.symm := Category.assoc _ _ _
  have heq_sr : s'.iso.hom ≍ r.iso.hom :=
    (CategoryTheory.conj_eqToHom_iff_heq s'.iso.hom r.iso.hom hX1 hX2).mp key
  have key_inv : s'.iso.inv = CategoryTheory.eqToHom hX2 ≫ r.iso.inv ≫ CategoryTheory.eqToHom hX1.symm := by
    have h : s'.iso.hom ≫ (CategoryTheory.eqToHom hX2 ≫ r.iso.inv ≫ CategoryTheory.eqToHom hX1.symm) = 𝟙 _ := by
      rw [key]
      simp [Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl, r.iso.hom_inv_id]
    have h2 := CategoryTheory.IsIso.inv_eq_of_hom_inv_id h
    have hinv : CategoryTheory.inv s'.iso.hom = s'.iso.inv :=
      CategoryTheory.IsIso.inv_eq_of_hom_inv_id s'.iso.hom_inv_id
    exact hinv ▸ h2
  have heq_sr_inv : s'.iso.inv ≍ r.iso.inv :=
    (CategoryTheory.conj_eqToHom_iff_heq s'.iso.inv r.iso.inv hX2 hX1).mp key_inv
  -- (hcancel removed; direct cancellation below)
  have hX1_qr : (U₁.v.app ⟨b'⟩).toFunctor.obj q'.fst = ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b'⟩).toFunctor.obj r.snd := by
    calc (U₁.v.app ⟨b'⟩).toFunctor.obj q'.fst
        = (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).obj q'.fst.down := rfl
      _ = (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).obj (Discrete.mk (t.app b' (R.toBase.app b' (R.space.map w x)))) := hX1_q
      _ = ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b'⟩).toFunctor.obj s'.snd := rfl
      _ = ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).app ⟨b'⟩).toFunctor.obj r.snd := congrArg _ h_snd
  have hX2_qr : (U₂.v.app ⟨b'⟩).toFunctor.obj q'.snd = (U₂.v.app ⟨b'⟩).toFunctor.obj r.fst := by
    calc (U₂.v.app ⟨b'⟩).toFunctor.obj q'.snd
        = (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor).obj q'.snd.down := rfl
      _ = (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor).obj (Discrete.mk (pt (U₂.V.obj)
          ((R.equiv b').obj (show ULift.{u + 1} (Discrete (R.space.obj b')) from ⟨⟨R.space.map w x⟩⟩)).fst)) := hX2_q
      _ = (U₂.v.app ⟨b'⟩).toFunctor.obj s'.fst := rfl
      _ = (U₂.v.app ⟨b'⟩).toFunctor.obj r.fst := congrArg _ h_fst
  -- formulas for q' and r
  have hq : q'.iso.hom =
      (U₁.v.naturality w.toLoc).hom.toNatTrans.app qB.fst ≫
        (X.map w.toLoc).toFunctor.map qB.iso.hom ≫
          (U₂.v.naturality w.toLoc).inv.toNatTrans.app qB.snd :=
    twoFibreProduct_map_obj_iso_hom.{u, u + 1} U₁.v U₂.v w qB
  have hr : r.iso.hom =
      (U₂.v.naturality w.toLoc).hom.toNatTrans.app s.fst ≫
        (X.map w.toLoc).toFunctor.map s.iso.hom ≫
          ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).naturality w.toLoc).inv.toNatTrans.app s.snd :=
    twoFibreProduct_map_obj_iso_hom.{u, u + 1} U₂.v (HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v) w s
  have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app
    (HodgeAtoms.Stack.ofPresheafHom t) U₁.v w.toLoc s.snd
  have hqB : qB.iso.hom = s.iso.inv := rfl
  have hXmap : (X.map w.toLoc).toFunctor.map qB.iso.hom = (X.map w.toLoc).toFunctor.map s.iso.inv := congrArg _ hqB
  have hq2 : q'.iso.hom =
      (U₁.v.naturality w.toLoc).hom.toNatTrans.app qB.fst ≫
        (X.map w.toLoc).toFunctor.map s.iso.inv ≫
          (U₂.v.naturality w.toLoc).inv.toNatTrans.app qB.snd := by
    have h := hq
    rw [hXmap] at h
    exact h
  have hr_inv : r.iso.inv =
      ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).naturality w.toLoc).hom.toNatTrans.app s.snd ≫
        (X.map w.toLoc).toFunctor.map s.iso.inv ≫
          (U₂.v.naturality w.toLoc).inv.toNatTrans.app s.fst := by
    let n2 := (U₂.v.naturality w.toLoc).hom.toNatTrans.app s.fst
    let i := (X.map w.toLoc).toFunctor.map s.iso.hom
    let m' := ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).naturality w.toLoc).inv.toNatTrans.app s.snd
    let m := ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).naturality w.toLoc).hom.toNatTrans.app s.snd
    let i' := (X.map w.toLoc).toFunctor.map s.iso.inv
    let n2' := (U₂.v.naturality w.toLoc).inv.toNatTrans.app s.fst
    have hinv_comp : m' ≫ m = 𝟙 _ :=
      congrArg (fun f => f.toNatTrans.app s.snd) ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).naturality w.toLoc).inv_hom_id
    have hxinv_hom : i ≫ i' = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, s.iso.hom_inv_id, CategoryTheory.Functor.map_id]
    have hu2inv_hom : n2 ≫ n2' = 𝟙 _ :=
      congrArg (fun f => f.toNatTrans.app s.fst) (U₂.v.naturality w.toLoc).hom_inv_id
    have h' : (n2 ≫ i ≫ m') ≫ (m ≫ i' ≫ n2') = 𝟙 _ := by
      calc (n2 ≫ i ≫ m') ≫ (m ≫ i' ≫ n2')
          = n2 ≫ (i ≫ (m' ≫ (m ≫ (i' ≫ n2')))) := by
            rw [Category.assoc, Category.assoc]
        _ = n2 ≫ (i ≫ ((m' ≫ m) ≫ (i' ≫ n2'))) := by
            rw [← Category.assoc m' m (i' ≫ n2')]
        _ = n2 ≫ (i ≫ (i' ≫ n2')) := by
            have e : ((m' ≫ m) ≫ (i' ≫ n2')) = (i' ≫ n2') := by
              rw [hinv_comp]
              exact Category.id_comp _
            exact congrArg (fun X => n2 ≫ (i ≫ X)) e
        _ = n2 ≫ ((i ≫ i') ≫ n2') := by rw [← Category.assoc i i' n2']
        _ = n2 ≫ (𝟙 _ ≫ n2') := by simp [hxinv_hom]
        _ = n2 ≫ n2' := congrArg (n2 ≫ ·) (Category.id_comp n2')
        _ = 𝟙 _ := hu2inv_hom
    have hr_exp : r.iso.hom = n2 ≫ i ≫ m' := hr
    have h : r.iso.hom ≫ (m ≫ i' ≫ n2') = 𝟙 _ := by
      rw [hr_exp]
      exact h'
    have h2 := CategoryTheory.IsIso.inv_eq_of_hom_inv_id h
    have hinv_r : CategoryTheory.inv r.iso.hom = r.iso.inv :=
      CategoryTheory.IsIso.inv_eq_of_hom_inv_id r.iso.hom_inv_id
    exact hinv_r ▸ h2
  -- B1 = D1 (right outer factors equal, qB.snd = s.fst by eta)
  have hB : (U₂.v.naturality w.toLoc).inv.toNatTrans.app qB.snd
      = (U₂.v.naturality w.toLoc).inv.toNatTrans.app s.fst := rfl
  -- C1 = E ≫ A1 (left outer factor via comp)
  have hC : ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).naturality w.toLoc).hom.toNatTrans.app s.snd
      = (U₁.v.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.Stack.ofPresheafHom t).naturality w.toLoc).hom.toNatTrans.app s.snd)
        ≫ (U₁.v.naturality w.toLoc).hom.toNatTrans.app qB.fst := hcomp
  -- discrete endpoint equality for E
  have hU : (((HodgeAtoms.Stack.ofPresheafHom t).app ⟨b'⟩).toFunctor.obj r.snd) = q'.fst := by
    have ht1 : pt (yoneda.obj T) r.snd = R.toBase.app b' (R.space.map w x) := by
      have e1 : pt (yoneda.obj T) r.snd = (yoneda.obj T).map w.unop.op (pt (yoneda.obj T) s.snd) :=
        pt_map (yoneda.obj T) w.unop s.snd
      have e2 : pt (yoneda.obj T) s.snd = R.toBase.app b x := rfl
      have e3 : R.toBase.app b' (R.space.map w x) = (yoneda.obj T).map w.unop.op (R.toBase.app b x) :=
        NatTrans.naturality_apply R.toBase w x
      rw [e1, e2, ← e3]
    have hptU : pt (U₁.V.obj) (((HodgeAtoms.Stack.ofPresheafHom t).app ⟨b'⟩).toFunctor.obj r.snd)
        = pt (U₁.V.obj) q'.fst := by
      have hL : pt (U₁.V.obj) (((HodgeAtoms.Stack.ofPresheafHom t).app ⟨b'⟩).toFunctor.obj r.snd)
          = t.app b' (pt (yoneda.obj T) r.snd) := rfl
      have hR : pt (U₁.V.obj) q'.fst = t.app b' (R.toBase.app b' (R.space.map w x)) :=
        congrArg Discrete.as hfst
      rw [hL, ht1, hR]
    show ULift.up (Discrete.mk (pt (U₁.V.obj) (((HodgeAtoms.Stack.ofPresheafHom t).app ⟨b'⟩).toFunctor.obj r.snd)))
        = ULift.up (Discrete.mk (pt (U₁.V.obj) q'.fst))
    rw [hptU]
  have hφ : (((HodgeAtoms.Stack.ofPresheafHom t).naturality w.toLoc).hom.toNatTrans.app s.snd)
      = CategoryTheory.eqToHom hU := Discrete.hom_eq
  have hE : (U₁.v.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.Stack.ofPresheafHom t).naturality w.toLoc).hom.toNatTrans.app s.snd)
      = CategoryTheory.eqToHom hX1_qr.symm := by
    have h_eq : (((HodgeAtoms.Stack.ofPresheafHom t).naturality w.toLoc).hom.toNatTrans.app s.snd)
        = CategoryTheory.eqToHom hU := Discrete.hom_eq
    have h1 : (U₁.v.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.Stack.ofPresheafHom t).naturality w.toLoc).hom.toNatTrans.app s.snd)
        = CategoryTheory.eqToHom (congrArg (U₁.v.app ⟨b'⟩).toFunctor.obj hU) := by
      have step := CategoryTheory.eqToHom_map (U₁.v.app ⟨b'⟩).toFunctor hU
      rw [h_eq]
      exact step
    have h2 : CategoryTheory.eqToHom (congrArg (U₁.v.app ⟨b'⟩).toFunctor.obj hU)
        = CategoryTheory.eqToHom hX1_qr.symm := rfl
    exact h1.trans h2
  -- q' and r_inv differ only by E on the left
  have hX2_id : CategoryTheory.eqToHom hX2_qr.symm = 𝟙 _ := rfl
  have h_rinv_eq : r.iso.inv = CategoryTheory.eqToHom hX1_qr.symm ≫ q'.iso.hom := by
    let C1 := ((HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v).naturality w.toLoc).hom.toNatTrans.app s.snd
    let I' := (X.map w.toLoc).toFunctor.map s.iso.inv
    let D1 := (U₂.v.naturality w.toLoc).inv.toNatTrans.app s.fst
    let E := (U₁.v.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.Stack.ofPresheafHom t).naturality w.toLoc).hom.toNatTrans.app s.snd)
    let A1 := (U₁.v.naturality w.toLoc).hom.toNatTrans.app qB.fst
    let B1 := (U₂.v.naturality w.toLoc).inv.toNatTrans.app qB.snd
    have s1 : r.iso.inv = C1 ≫ I' ≫ D1 := hr_inv
    have s2a : C1 ≫ I' ≫ D1 = (E ≫ A1) ≫ I' ≫ D1 := congrArg (fun X => X ≫ I' ≫ D1) hC
    have s2b : (E ≫ A1) ≫ I' ≫ D1 = (E ≫ A1) ≫ I' ≫ B1 := congrArg (fun Y => (E ≫ A1) ≫ I' ≫ Y) hB.symm
    have s2 : C1 ≫ I' ≫ D1 = (E ≫ A1) ≫ I' ≫ B1 := s2a.trans s2b
    have s3 : (E ≫ A1) ≫ I' ≫ B1 = E ≫ (A1 ≫ I' ≫ B1) := Category.assoc _ _ _
    have s4 : E ≫ (A1 ≫ I' ≫ B1) = E ≫ q'.iso.hom := congrArg (fun Z => E ≫ Z) hq2.symm
    have s5 : E ≫ q'.iso.hom = CategoryTheory.eqToHom hX1_qr.symm ≫ q'.iso.hom := congrArg (fun W => W ≫ q'.iso.hom) hE
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
  have hq_eq : q'.iso.hom = CategoryTheory.eqToHom hX1_qr ≫ r.iso.inv := by
    have t1 : q'.iso.hom = 𝟙 _ ≫ q'.iso.hom := (Category.id_comp _).symm
    have t2 : (𝟙 _ : (U₁.v.app ⟨b'⟩).toFunctor.obj q'.fst ⟶ (U₁.v.app ⟨b'⟩).toFunctor.obj q'.fst)
        = CategoryTheory.eqToHom hX1_qr ≫ CategoryTheory.eqToHom hX1_qr.symm := by
          rw [CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl]
    have t3 : 𝟙 _ ≫ q'.iso.hom
        = (CategoryTheory.eqToHom hX1_qr ≫ CategoryTheory.eqToHom hX1_qr.symm) ≫ q'.iso.hom :=
          congrArg (fun V => V ≫ q'.iso.hom) t2
    have t4 : (CategoryTheory.eqToHom hX1_qr ≫ CategoryTheory.eqToHom hX1_qr.symm) ≫ q'.iso.hom
        = CategoryTheory.eqToHom hX1_qr ≫ (CategoryTheory.eqToHom hX1_qr.symm ≫ q'.iso.hom) :=
          Category.assoc _ _ _
    have t5 : CategoryTheory.eqToHom hX1_qr ≫ (CategoryTheory.eqToHom hX1_qr.symm ≫ q'.iso.hom)
        = CategoryTheory.eqToHom hX1_qr ≫ r.iso.inv := congrArg (fun U => CategoryTheory.eqToHom hX1_qr ≫ U) h_rinv_eq.symm
    exact t1.trans (t3.trans (t4.trans t5))
  have hqr : q'.iso.hom = CategoryTheory.eqToHom hX1_qr ≫ r.iso.inv ≫ CategoryTheory.eqToHom hX2_qr.symm := by
    have u1 : q'.iso.hom = CategoryTheory.eqToHom hX1_qr ≫ r.iso.inv := hq_eq
    have u2a : r.iso.inv = r.iso.inv ≫ CategoryTheory.eqToHom hX2_qr.symm :=
      (Category.comp_id r.iso.inv).symm
    have u2 : CategoryTheory.eqToHom hX1_qr ≫ r.iso.inv
        = CategoryTheory.eqToHom hX1_qr ≫ r.iso.inv ≫ CategoryTheory.eqToHom hX2_qr.symm :=
      congrArg (fun W => CategoryTheory.eqToHom hX1_qr ≫ W) u2a
    exact u1.trans u2
  have heq_qr : q'.iso.hom ≍ r.iso.inv :=
    (CategoryTheory.conj_eqToHom_iff_heq q'.iso.hom r.iso.inv hX1_qr hX2_qr).mp hqr
  exact heq_qr.trans heq_sr_inv.symm

end HodgeAtoms.Stack
