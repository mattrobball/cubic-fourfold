module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarIso_natural
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarOneIsoApp.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarZeroIsoApp.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarMulIsoApp.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_map_id
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.child4
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_naturality.api
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.scalarOne_fiber_naturality
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.scalarZero_fiber_naturality
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.scalarMul_fiber_naturality

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)
set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)
set_option hygiene false in
local notation "prD" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "oneAction" => scalarSection true ≫ γ
local notation "zeroAction" => scalarSection false ≫ γ
local notation "zeroProjection" => totalStackProj P ≫ scalarZeroSection L
local notation "productAction" => scalarMultiply ≫ γ
local notation "iteratedAction" => scalarIterate (nativeScalarAction L) ≫ γ

set_option hygiene false in
local notation "Fibre(" T ")" =>
  Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

set_option backward.isDefEq.respectTransparency false in
private theorem totalStackMap_ι {S' S : C} (g : S' ⟶ S) (x : X.obj ⟨op S⟩)
    {p p' : P.obj ⟨op ((ι X S).obj x)⟩} (k : p ⟶ p') :
    totalStackMapHom P g ((ι ((ι X S).op.toPseudofunctor.comp P) x).map k) =
      (ι ((ι X S').op.toPseudofunctor.comp P) ((X.map g.op.toLoc).toFunctor.obj x)).map
        ((P.map (cartesianLift (F := X) x g).op.toLoc).toFunctor.map k) := by
  let J_obj : ∀ (T : C), Fibre(T) → P.CoGrothendieck :=
    fun T e => ⟨(ι X T).obj e.base, e.fiber⟩
  let J_hom : ∀ {T : C} {e e' : Fibre(T)}, (e ⟶ e') → (J_obj T e ⟶ J_obj T e') :=
    fun q => ⟨(ι X _).map q.base, q.fiber⟩
  let L_P (g : S' ⟶ S) (e : Fibre(S)) :
      J_obj S' ((totalStackMapObj P g) e) ⟶ J_obj S e :=
    cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base g)
  have J_mapHom : ∀ {e e' : Fibre(S)} (q : e ⟶ e'),
      J_hom (totalStackMapHom P g q) ≫ L_P g e' = L_P g e ≫ J_hom q := by
    intro e e' q
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (cartesianLift_comp_ι_map g q.base).symm ?_
    let p : P.obj ⟨op ⟨S, e.base⟩⟩ := e.fiber
    let p' : P.obj ⟨op ⟨S, e'.base⟩⟩ := e'.fiber
    let qf : p ⟶ (P.map ((ι X S).map q.base).op.toLoc).toFunctor.obj p' := q.fiber
    change ((P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map qf ≫
        (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map q.base) p').inv ≫
        pbEq (cartesianLift_comp_ι_map g q.base) p' ≫
        (pbComp ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base))
          (cartesianLift (F := X) e'.base g) p').hom) ≫
        (P.map ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base)).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base))
          (cartesianLift (F := X) e'.base g) p').inv =
      (𝟙 _ ≫ (P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map qf ≫
        (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map q.base) p').inv) ≫ eqToHom _
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← Category.assoc]
  have J_ι : ∀ {T : C} (y : X.obj ⟨op T⟩)
      {p p' : P.obj ⟨op ((ι X T).obj y)⟩} (h : p ⟶ p'),
      J_hom ((ι ((ι X T).op.toPseudofunctor.comp P) y).map h) =
        (ι P ((ι X T).obj y)).map h := by
    intro T y p p' h
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · dsimp [J_hom]
      rw [Pseudofunctor.CoGrothendieck.ι_map_base,
        Pseudofunctor.CoGrothendieck.ι_map_base]
      exact CategoryTheory.Functor.map_id (ι X T) y
    · simp [J_hom, Pseudofunctor.comp_mapId, PrelaxFunctor.map₂_eqToHom]
      rfl
  let e' : Fibre(S) := (ι ((ι X S).op.toPseudofunctor.comp P) x).obj p'
  have cancel_L_P : ∀ {a : Fibre(S')} {α β : a ⟶ totalStackMapObj P g e'},
      J_hom α ≫ L_P g e' = J_hom β ≫ L_P g e' → α = β := by
    intro a α β h
    have hbase : α.base = β.base := by
      have hx : (ι X S').map α.base ≫ cartesianLift (F := X) e'.base g =
          (ι X S').map β.base ≫ cartesianLift (F := X) e'.base g :=
        congrArg Pseudofunctor.CoGrothendieck.Hom.base h
      have hxf := Pseudofunctor.CoGrothendieck.Hom.congr hx
      change (α.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op S'⟩)).app _).inv) ≫
          (X.map (𝟙 S').op.toLoc).toFunctor.map (𝟙 _) ≫
          ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 S').op.toLoc)).app e'.base).inv =
        ((β.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op S'⟩)).app _).inv) ≫
          (X.map (𝟙 S').op.toLoc).toFunctor.map (𝟙 _) ≫
          ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 S').op.toLoc)).app e'.base).inv) ≫ eqToHom rfl at hxf
      rw [CategoryTheory.Functor.map_id, eqToHom_refl, Category.comp_id] at hxf
      erw [Category.id_comp] at hxf
      exact (cancel_mono (((Cat.Hom.toNatIso (X.mapId ⟨op S'⟩)).app _).inv)).mp
        ((cancel_mono (((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 S').op.toLoc)).app
          e'.base).inv)).mp hxf)
    cases α with
    | mk αb αf =>
      cases β with
      | mk βb βf =>
        dsimp at hbase
        subst hbase
        have hpf := Pseudofunctor.CoGrothendieck.Hom.congr h
        let p : P.obj ⟨op ⟨S, e'.base⟩⟩ := e'.fiber
        let a0 : P.obj ⟨op ((ι X S').obj a.base)⟩ := a.fiber
        let αf' : a0 ⟶ (P.map ((ι X S').map αb).op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) e'.base g).op.toLoc).toFunctor.obj p) := αf
        let βf' : a0 ⟶ (P.map ((ι X S').map αb).op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) e'.base g).op.toLoc).toFunctor.obj p) := βf
        change αf' ≫ (P.map ((ι X S').map αb).op.toLoc).toFunctor.map (𝟙 _) ≫
            (pbComp ((ι X S').map αb) (cartesianLift (F := X) e'.base g) p).inv =
          (βf' ≫ (P.map ((ι X S').map αb).op.toLoc).toFunctor.map (𝟙 _) ≫
            (pbComp ((ι X S').map αb) (cartesianLift (F := X) e'.base g) p).inv) ≫
            eqToHom rfl at hpf
        erw [CategoryTheory.Functor.map_id, Category.id_comp] at hpf
        rw [eqToHom_refl, Category.comp_id] at hpf
        have hfeq : αf' = βf' :=
          (cancel_mono (pbComp ((ι X S').map αb)
            (cartesianLift (F := X) e'.base g) p).inv).mp hpf
        exact congrArg (Pseudofunctor.CoGrothendieck.Hom.mk αb) hfeq
  apply cancel_L_P
  rw [J_mapHom, J_ι, J_ι]
  exact cartesianLift_comp_ι_map (cartesianLift (F := X) x g) k

set_option backward.isDefEq.respectTransparency false in
private theorem precomp_mapId_inv_app (T : C) (x : X.obj ⟨op T⟩)
    (q : P.obj ⟨op ((ι X T).obj x)⟩) :
    (((ι X T).op.toPseudofunctor.comp P).mapId ⟨op x⟩).inv.toNatTrans.app q =
      (P.mapId ⟨op ((ι X T).obj x)⟩).inv.toNatTrans.app q ≫
        eqToHom (congrArg (fun u : (ι X T).obj x ⟶ (ι X T).obj x =>
          (P.map u.op.toLoc).toFunctor.obj q) ((ι X T).map_id x).symm) := by
  have h : (((ι X T).op.toPseudofunctor.comp P).mapId ⟨op x⟩).inv =
      (P.mapId ⟨op ((ι X T).obj x)⟩).inv ≫
        eqToHom (congrArg P.map (congrArg (fun u : (ι X T).obj x ⟶ (ι X T).obj x => u.op.toLoc)
          ((ι X T).map_id x).symm)) := by
    rw [Pseudofunctor.comp_mapId, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv,
      Functor.toPseudofunctor_mapId, eqToIso.inv, PrelaxFunctor.map₂_eqToHom]
    rfl
  rw [h, Cat.Hom₂.comp_app, Cat.eqToHom_app]

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarAction_map_ι (T : LocallyDiscrete Cᵒᵖ)
    (x : X.obj T) {p₁ p₂ : P.obj ⟨op ((ι X T.as.unop).obj x)⟩}
    {u v : (D).obj T} (k : u ⟶ v)
    (hu : u.snd = (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).obj p₁)
    (hv : v.snd = (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).obj p₂)
    (m : p₁ ⟶ p₂)
    (hk : k.snd = eqToHom hu ≫
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map m ≫ eqToHom hv.symm)
    (h : u.fst.1.as = v.fst.1.as)
    (hsrc : ((γ).app T).toFunctor.obj u =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).obj
        ((L.scalar ((ι X T.as.unop).obj x) u.fst.1.as).obj p₁))
    (htgt : ((γ).app T).toFunctor.obj v =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).obj
        ((L.scalar ((ι X T.as.unop).obj x) v.fst.1.as).obj p₂)) :
    ((γ).app T).toFunctor.map k =
      eqToHom hsrc ≫
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map
          ((L.scalar ((ι X T.as.unop).obj x) u.fst.1.as).map m ≫
            eqToHom (congrArg (fun r => (L.scalar ((ι X T.as.unop).obj x) r).obj p₂) h)) ≫
        eqToHom htgt.symm := by
  rcases u with ⟨⟨⟨s₁⟩, a₁⟩, usnd, uiso⟩
  rcases v with ⟨⟨⟨s₂⟩, a₂⟩, vsnd, viso⟩
  dsimp at hu hv h hsrc htgt
  subst hu
  subst hv
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hk ⊢
  let c := (ι X T.as.unop).obj x
  have hι : (ι X T.as.unop).map (𝟙 x) = 𝟙 c := (ι X T.as.unop).map_id x
  have h' : s₁ = ((forget X).op ⋙ R).map ((ι X T.as.unop).map k.snd.base).op s₂ := by
    rw [hk]
    change s₁ = ((forget X).op ⋙ R).map ((ι X T.as.unop).map (𝟙 x)).op s₂
    rw [hι, h]
    exact (((forget X).op ⋙ R).map_id_apply (op c) s₂).symm
  have hmap := nativeScalarAction_map L T k h'
  rw [hmap]
  clear hmap
  revert h'
  rw [hk]
  intro h'
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  dsimp only [Pseudofunctor.CoGrothendieck.Hom.fiber]
  rw [Pseudofunctor.CoGrothendieck.ι_map_fiber, Pseudofunctor.CoGrothendieck.ι_map_fiber,
    eqToHom_refl, Category.comp_id]
  rw [precomp_mapId_inv_app T.as.unop x p₂,
    precomp_mapId_inv_app T.as.unop x ((L.scalar c s₂).obj p₂)]
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  have htail :
      ∀ (g : c ⟶ c) (hg : g = 𝟙 c)
        (r₁ r₂ : ((forget X).op ⋙ R).obj (op c))
        (hr : r₁ = r₂)
        (hr' : r₁ = ((forget X).op ⋙ R).map g.op r₂),
      (L.scalar c r₁).map ((P.mapId ⟨op c⟩).inv.toNatTrans.app p₂) ≫
        (L.scalar c r₁).map (eqToHom (congrArg (fun u : c ⟶ c =>
          (P.map u.op.toLoc).toFunctor.obj p₂) hg.symm)) ≫
        eqToHom (congrArg (fun r => (L.scalar c r).obj ((P.map g.op.toLoc).toFunctor.obj p₂)) hr') ≫
        (L.scalarRestriction g r₂).inv.app p₂ =
      eqToHom (congrArg (fun r => (L.scalar c r).obj p₂) hr) ≫
        (P.mapId ⟨op c⟩).inv.toNatTrans.app ((L.scalar c r₂).obj p₂) ≫
        eqToHom (congrArg (fun u : c ⟶ c =>
          (P.map u.op.toLoc).toFunctor.obj ((L.scalar c r₂).obj p₂)) hg.symm) := by
    intro g hg r₁ r₂ hr hr'
    subst hg
    subst hr
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact HodgeAtoms.scalarTotalAction_id_fiber L c r₁ p₂
  exact htail ((ι X T.as.unop).map (𝟙 x)) hι s₁ s₂ h h'

set_option backward.isDefEq.respectTransparency false in
def nativeScalarOneIso (T : LocallyDiscrete Cᵒᵖ) : (𝟙 E : E ⟶ E).app T ≅ (oneAction).app T :=
  Cat.Hom.isoMk (NatIso.ofComponents (nativeScalarOneIsoApp L T)
    (fun k => (nativeScalarIso_natural L).1 T k))

set_option backward.isDefEq.respectTransparency false in
def nativeScalarZeroIso (T : LocallyDiscrete Cᵒᵖ) : (zeroAction).app T ≅ (zeroProjection).app T :=
  Cat.Hom.isoMk (NatIso.ofComponents (nativeScalarZeroIsoApp L T)
    (fun k => (nativeScalarIso_natural L).2.1 T k))

set_option backward.isDefEq.respectTransparency false in
def nativeScalarMulIso (T : LocallyDiscrete Cᵒᵖ) : (productAction).app T ≅ (iteratedAction).app T :=
  Cat.Hom.isoMk (NatIso.ofComponents (nativeScalarMulIsoApp L T)
    (fun k => (nativeScalarIso_natural L).2.2 T k))

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_action_modification_pullback_one"]
private theorem nativeScalarOneIso_pullback :
    ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b),
      (E).map f ◁ (nativeScalarOneIso L b).hom ≫ ((oneAction).naturality f).hom =
        ((𝟙 E : E ⟶ E).naturality f).hom ≫ (nativeScalarOneIso L a).hom ▷ (E).map f := by
  intro a b f
  ext e
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.id_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Category.id_comp]
  let x := e.base
  let c₀ := (ι X a.as.unop).obj x
  let p : P.obj ⟨op c₀⟩ := e.fiber
  let x' := (X.map f).toFunctor.obj x
  let c := cartesianLift (F := X) x f.as.unop
  let F := (P.map c.op.toLoc).toFunctor
  let I' := ι ((ι X b.as.unop).op.toPseudofunctor.comp P) x'
  let d := (ι X b.as.unop).obj x'
  have h1 : (nativeScalarOneIso L b).hom.toNatTrans.app (((E).map f).toFunctor.obj e) =
      I'.map ((L.scalarOne d).inv.app (F.obj p)) :=
    nativeScalarOneIsoApp_hom L b (((E).map f).toFunctor.obj e)
  have h2 : ((γ).app b).toFunctor.map
        (((scalarSection (R := R) (P := P) true).naturality f).hom.toNatTrans.app e) =
      I'.map ((L.scalar d 1).map (𝟙 (F.obj p)) ≫
        eqToHom (congrArg (fun r => (L.scalar d r).obj (F.obj p))
          (map_one (R.map f.as).hom).symm)) := by
    have hk : (((scalarSection (R := R) (P := P) true).naturality f).hom.toNatTrans.app e).snd =
        I'.map (𝟙 (F.obj p)) := by
      have hsnd :
          (((scalarSection (R := R) (P := P) true).naturality f).hom.toNatTrans.app e).snd =
            ((𝟙 E : E ⟶ E).naturality f).hom.toNatTrans.app e := rfl
      rw [hsnd, Pseudofunctor.StrongTrans.id_naturality_hom_app, I'.map_id]
      rfl
    have hres := nativeScalarAction_map_ι L b x'
      (((scalarSection (R := R) (P := P) true).naturality f).hom.toNatTrans.app e)
      rfl rfl (𝟙 (F.obj p))
      (by simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hk)
      (map_one (R.map f.as).hom).symm rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hres
    exact hres
  have h3 : ((γ).naturality f).hom.toNatTrans.app
        (((scalarSection (R := R) (P := P) true).app a).toFunctor.obj e) =
      I'.map ((L.scalarRestriction c 1).inv.app p) := rfl
  have hR : ((E).map f).toFunctor.map ((nativeScalarOneIso L a).hom.toNatTrans.app e) =
      I'.map (F.map ((L.scalarOne c₀).inv.app p)) := by
    change (totalStackMap P f.as.unop).map (nativeScalarOneIsoApp L a e).hom = _
    rw [totalStackMap_map, nativeScalarOneIsoApp_hom]
    exact totalStackMap_ι f.as.unop x ((L.scalarOne c₀).inv.app p)
  rw [h1, h2, h3, hR, ← I'.map_comp, ← I'.map_comp]
  have hfib := (L.scalarOne_fiber_naturality c (𝟙 (F.obj p))).symm
  rw [Category.id_comp] at hfib
  exact congrArg I'.map hfib

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_action_modification_pullback_zero"]
private theorem nativeScalarZeroIso_pullback :
    ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b),
      (E).map f ◁ (nativeScalarZeroIso L b).hom ≫ ((zeroProjection).naturality f).hom =
        ((zeroAction).naturality f).hom ≫ (nativeScalarZeroIso L a).hom ▷ (E).map f := by
  intro a b f
  ext e
  let _ := L.monoidal
  let _ := (L.restrictionMonoidal : ∀ {u v : LocallyDiscrete X.CoGrothendieckᵒᵖ} (g : u ⟶ v),
    (P.map g).toFunctor.Monoidal)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
  let x := e.base
  let c₀ := (ι X a.as.unop).obj x
  let p : P.obj ⟨op c₀⟩ := e.fiber
  let x' := (X.map f).toFunctor.obj x
  let c := cartesianLift (F := X) x f.as.unop
  let F := (P.map c.op.toLoc).toFunctor
  let I' := ι ((ι X b.as.unop).op.toPseudofunctor.comp P) x'
  let d := (ι X b.as.unop).obj x'
  have hL1 : (nativeScalarZeroIso L b).hom.toNatTrans.app (((E).map f).toFunctor.obj e) =
      I'.map ((L.scalarZero d).hom.app (F.obj p)) :=
    nativeScalarZeroIsoApp_hom L b (((E).map f).toFunctor.obj e)
  have hL2 : ((scalarZeroSection L).app b).toFunctor.map
        (((totalStackProj P).naturality f).hom.toNatTrans.app e) = 𝟙 _ :=
    ((scalarZeroSection L).app b).toFunctor.map_id x'
  have hL3 : ((scalarZeroSection L).naturality f).hom.toNatTrans.app
        (((totalStackProj P).app a).toFunctor.obj e) =
      I'.map (Functor.LaxMonoidal.ε F) := by
    change (scalarZeroRestriction L f.as.unop).hom.app x = _
    rw [scalarZeroRestriction_hom_app]
    rfl
  have hR1 : ((γ).app b).toFunctor.map
        (((scalarSection (R := R) (P := P) false).naturality f).hom.toNatTrans.app e) =
      I'.map ((L.scalar d 0).map (𝟙 (F.obj p)) ≫
        eqToHom (congrArg (fun r => (L.scalar d r).obj (F.obj p))
          (map_zero (R.map f.as).hom).symm)) := by
    have hk : (((scalarSection (R := R) (P := P) false).naturality f).hom.toNatTrans.app e).snd =
        I'.map (𝟙 (F.obj p)) := by
      have hsnd :
          (((scalarSection (R := R) (P := P) false).naturality f).hom.toNatTrans.app e).snd =
            ((𝟙 E : E ⟶ E).naturality f).hom.toNatTrans.app e := rfl
      rw [hsnd, Pseudofunctor.StrongTrans.id_naturality_hom_app, I'.map_id]
      rfl
    have hres := nativeScalarAction_map_ι L b x'
      (((scalarSection (R := R) (P := P) false).naturality f).hom.toNatTrans.app e)
      rfl rfl (𝟙 (F.obj p))
      (by simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hk)
      (map_zero (R.map f.as).hom).symm rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hres
    exact hres
  have hR2 : ((γ).naturality f).hom.toNatTrans.app
        (((scalarSection (R := R) (P := P) false).app a).toFunctor.obj e) =
      I'.map ((L.scalarRestriction c 0).inv.app p) := rfl
  have hR3 : ((E).map f).toFunctor.map ((nativeScalarZeroIso L a).hom.toNatTrans.app e) =
      I'.map (F.map ((L.scalarZero c₀).hom.app p)) := by
    change (totalStackMap P f.as.unop).map (nativeScalarZeroIsoApp L a e).hom = _
    rw [totalStackMap_map, nativeScalarZeroIsoApp_hom]
    exact totalStackMap_ι f.as.unop x ((L.scalarZero c₀).hom.app p)
  have hL23 : ((scalarZeroSection L).app b).toFunctor.map
        (((totalStackProj P).naturality f).hom.toNatTrans.app e) ≫
      ((scalarZeroSection L).naturality f).hom.toNatTrans.app
        (((totalStackProj P).app a).toFunctor.obj e) =
      I'.map (Functor.LaxMonoidal.ε F) := by
    rw [hL2, Category.id_comp]
    exact hL3
  rw [hL1, hL23, hR1, hR2, hR3,
    ← I'.map_comp, ← I'.map_comp, ← I'.map_comp]
  exact congrArg I'.map (L.scalarZero_fiber_naturality c (𝟙 (F.obj p))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarAction_map_scalarIterate_naturality
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (y : (D₂).obj a) :
    let s := y.fst.1.as
    let t := y.snd.fst.1.as
    let e := y.snd.snd
    let x := e.base
    let c₀ := (ι X a.as.unop).obj x
    let p : P.obj ⟨op c₀⟩ := e.fiber
    let x' := (X.map f).toFunctor.obj x
    let c := cartesianLift (F := X) x f.as.unop
    let I' := ι ((ι X b.as.unop).op.toPseudofunctor.comp P) x'
    let d := (ι X b.as.unop).obj x'
    let s' := R.map f.as s
    ((γ).app b).toFunctor.map
        (((scalarIterate γ).naturality f).hom.toNatTrans.app y) =
      I'.map ((L.scalar d s').map ((L.scalarRestriction c t).inv.app p)) := by
  intro s t e x c₀ p x' c I' d s'
  have hk : (((scalarIterate γ).naturality f).hom.toNatTrans.app y).snd =
      I'.map ((L.scalarRestriction c t).inv.app p) := by
    change (((prD ≫ γ).naturality f).hom.toNatTrans.app y) = _
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    have hprD : ((prD).naturality f).hom.toNatTrans.app y = 𝟙 _ := rfl
    rw [hprD, ((γ).app b).toFunctor.map_id, Category.id_comp]
    rfl
  have hres := nativeScalarAction_map_ι L b x'
    (((scalarIterate γ).naturality f).hom.toNatTrans.app y)
    rfl rfl ((L.scalarRestriction c t).inv.app p)
    (by simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hk)
    rfl rfl rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hres
  exact hres

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarAction_map_scalarMultiply_naturality
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (y : (D₂).obj a) :
    let s := y.fst.1.as
    let t := y.snd.fst.1.as
    let e := y.snd.snd
    let x := e.base
    let c₀ := (ι X a.as.unop).obj x
    let p : P.obj ⟨op c₀⟩ := e.fiber
    let x' := (X.map f).toFunctor.obj x
    let c := cartesianLift (F := X) x f.as.unop
    let F := (P.map c.op.toLoc).toFunctor
    let I' := ι ((ι X b.as.unop).op.toPseudofunctor.comp P) x'
    let d := (ι X b.as.unop).obj x'
    let s' := R.map f.as s
    let t' := R.map f.as t
    ((γ).app b).toFunctor.map
        (((scalarMultiply (R := R) (P := P)).naturality f).hom.toNatTrans.app y) =
      I'.map ((L.scalar d (s' * t')).map (𝟙 (F.obj p)) ≫
        eqToHom (congrArg (fun r => (L.scalar d r).obj (F.obj p))
          (map_mul (R.map f.as).hom s t).symm)) := by
  intro s t e x c₀ p x' c F I' d s' t'
  have hk : (((scalarMultiply (R := R) (P := P)).naturality f).hom.toNatTrans.app y).snd =
      I'.map (𝟙 (F.obj p)) := by
    have hsnd : (((scalarMultiply (R := R) (P := P)).naturality f).hom.toNatTrans.app y).snd =
        ((prD ≫ prE).naturality f).hom.toNatTrans.app y := rfl
    rw [hsnd, Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    have hprD : ((prD).naturality f).hom.toNatTrans.app y = 𝟙 _ := rfl
    rw [hprD, ((prE).app b).toFunctor.map_id, Category.id_comp]
    have hprE : ((prE).naturality f).hom.toNatTrans.app (((prD).app a).toFunctor.obj y) =
        𝟙 _ := rfl
    rw [hprE, I'.map_id]
    rfl
  have hres := nativeScalarAction_map_ι L b x'
    (((scalarMultiply (R := R) (P := P)).naturality f).hom.toNatTrans.app y)
    rfl rfl (𝟙 (F.obj p))
    (by simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hk)
    (map_mul (R.map f.as).hom s t).symm rfl rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hres
  exact hres

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_action_modification_pullback_mul"]
private theorem nativeScalarMulIso_pullback :
    ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b),
      (D₂).map f ◁ (nativeScalarMulIso L b).hom ≫ ((iteratedAction).naturality f).hom =
        ((productAction).naturality f).hom ≫ (nativeScalarMulIso L a).hom ▷ (E).map f := by
  intro a b f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext y
  rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  let s := y.fst.1.as
  let t := y.snd.fst.1.as
  let e := y.snd.snd
  let x := e.base
  let c₀ := (ι X a.as.unop).obj x
  let p : P.obj ⟨op c₀⟩ := e.fiber
  let x' := (X.map f).toFunctor.obj x
  let c := cartesianLift (F := X) x f.as.unop
  let F := (P.map c.op.toLoc).toFunctor
  let I' := ι ((ι X b.as.unop).op.toPseudofunctor.comp P) x'
  let d := (ι X b.as.unop).obj x'
  let s' := R.map f.as s
  let t' := R.map f.as t
  have hL1 : (nativeScalarMulIso L b).hom.toNatTrans.app (((D₂).map f).toFunctor.obj y) =
      I'.map ((L.scalarMul d s' t').hom.app (F.obj p)) :=
    nativeScalarMulIsoApp_hom L b (((D₂).map f).toFunctor.obj y)
  have hL2 := nativeScalarAction_map_scalarIterate_naturality L f y
  have hL3 : ((γ).naturality f).hom.toNatTrans.app
        (((scalarIterate γ).app a).toFunctor.obj y) =
      I'.map ((L.scalarRestriction c s).inv.app ((L.scalar c₀ t).obj p)) := rfl
  have hR1 := nativeScalarAction_map_scalarMultiply_naturality L f y
  have hR2 : ((γ).naturality f).hom.toNatTrans.app
        (((scalarMultiply (R := R) (P := P)).app a).toFunctor.obj y) =
      I'.map ((L.scalarRestriction c (s * t)).inv.app p) := rfl
  have hR3 : ((E).map f).toFunctor.map ((nativeScalarMulIso L a).hom.toNatTrans.app y) =
      I'.map (F.map ((L.scalarMul c₀ s t).hom.app p)) := by
    change (totalStackMap P f.as.unop).map (nativeScalarMulIsoApp L a y).hom = _
    rw [totalStackMap_map, nativeScalarMulIsoApp_hom]
    exact totalStackMap_ι f.as.unop x ((L.scalarMul c₀ s t).hom.app p)
  have hfib : (L.scalarMul d s' t').hom.app (F.obj p) ≫
      ((L.scalar d s').map ((L.scalarRestriction c t).inv.app p) ≫
        (L.scalarRestriction c s).inv.app ((L.scalar c₀ t).obj p)) =
      (((L.scalar d (s' * t')).map (𝟙 (F.obj p)) ≫
        eqToHom (congrArg (fun r => (L.scalar d r).obj (F.obj p))
          (map_mul (R.map f.as).hom s t).symm)) ≫
        (L.scalarRestriction c (s * t)).inv.app p) ≫
        F.map ((L.scalarMul c₀ s t).hom.app p) := by
    have h0 := (L.scalarMul_fiber_naturality c (𝟙 (F.obj p))
      (rfl : s' = ((forget X).op ⋙ R).map c.op s)
      (rfl : t' = ((forget X).op ⋙ R).map c.op t)).symm
    have hw : ((L.scalar (Pseudofunctor.CoGrothendieck.domainCartesianLift x f.as.unop) t').map
          (𝟙 (F.obj p)) ≫ eqToHom rfl) ≫ (L.scalarRestriction c t).inv.app p =
        (L.scalarRestriction c t).inv.app p := by
      rw [eqToHom_refl, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only at h0
    rw [hw, eqToHom_refl, Category.comp_id] at h0
    exact h0
  rw [hL1, hL2, hL3, hR1, hR2, hR3, ← I'.map_comp, ← I'.map_comp, ← I'.map_comp, ← I'.map_comp]
  exact congrArg I'.map hfib

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_action_modification_pullback"]
theorem nativeScalarIso_pullback :
    (∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b), (E).map f ◁ (nativeScalarOneIso L b).hom ≫ ((oneAction).naturality f).hom =
      ((𝟙 E : E ⟶ E).naturality f).hom ≫ (nativeScalarOneIso L a).hom ▷ (E).map f) ∧
    (∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b), (E).map f ◁ (nativeScalarZeroIso L b).hom ≫ ((zeroProjection).naturality f).hom =
      ((zeroAction).naturality f).hom ≫ (nativeScalarZeroIso L a).hom ▷ (E).map f) ∧
    (∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b), (D₂).map f ◁ (nativeScalarMulIso L b).hom ≫ ((iteratedAction).naturality f).hom =
      ((productAction).naturality f).hom ≫ (nativeScalarMulIso L a).hom ▷ (E).map f) := by
  exact ⟨nativeScalarOneIso_pullback L, ⟨nativeScalarZeroIso_pullback L, nativeScalarMulIso_pullback L⟩⟩

set_option backward.isDefEq.respectTransparency false in
def nativeScalarOne : (𝟙 E : E ⟶ E) ≅ oneAction :=
  Pseudofunctor.StrongTrans.isoMk (nativeScalarOneIso L) ((nativeScalarIso_pullback L).1)

set_option backward.isDefEq.respectTransparency false in
def nativeScalarZero : zeroAction ≅ zeroProjection :=
  Pseudofunctor.StrongTrans.isoMk (nativeScalarZeroIso L) ((nativeScalarIso_pullback L).2.1)

set_option backward.isDefEq.respectTransparency false in
def nativeScalarMul : productAction ≅ iteratedAction :=
  Pseudofunctor.StrongTrans.isoMk (nativeScalarMulIso L) ((nativeScalarIso_pullback L).2.2)

end HodgeAtoms.Stack
