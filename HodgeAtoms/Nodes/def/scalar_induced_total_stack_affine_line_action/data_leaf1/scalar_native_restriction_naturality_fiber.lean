module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action_fibre
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_restriction_naturality_fiber_coherence

public section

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

local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_native_restriction_naturality_fiber"]
theorem nativeScalarRestriction_naturality_fiber {T T' : C} (f : T' ⟶ T)
    {a b : (D).obj ⟨op T⟩} (k : a ⟶ b)
    (hbase :
      ((((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫
          (nativeScalarRestrictionApp L f b).hom).base =
        ((nativeScalarRestrictionApp L f a).hom ≫
          (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).base) :
    ((((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫
        (nativeScalarRestrictionApp L f b).hom).fiber =
      (((nativeScalarRestrictionApp L f a).hom ≫
        (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).fiber ≫
        eqToHom (hbase ▸ rfl)) := by
  have hSnd : (((D).map f.op.toLoc).toFunctor.map k).snd =
      ((totalStack P).map f.op.toLoc).toFunctor.map k.snd := rfl
  have hBase : (((D).map f.op.toLoc).toFunctor.map k).snd.base =
      (X.map f.op.toLoc).toFunctor.map k.snd.base := by
    rw [hSnd]
    rfl
  have hActionBase {U : C} {a b : (D).obj ⟨op U⟩} (q : a ⟶ b) :
      ((nativeScalarActionApp L U).map q).base = q.snd.base := by
    rfl
  have hTotalBase {a b : (D).obj ⟨op T⟩} (q : a ⟶ b) :
      (((totalStack P).map f.op.toLoc).toFunctor.map
        ((nativeScalarActionApp L T).map q)).base =
        (X.map f.op.toLoc).toFunctor.map q.snd.base := by
    change (totalStackMapHom P f ((nativeScalarActionApp L T).map q)).base = _
    rfl
  have hCanon :
      ((((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫
          (nativeScalarRestrictionApp L f b).hom).base =
        ((nativeScalarRestrictionApp L f a).hom ≫
          (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).base := by
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    simp [nativeScalarRestrictionApp, Pseudofunctor.CoGrothendieck.ι_map_base,
      Category.comp_id, Category.id_comp]
    rw [hActionBase, hBase, hTotalBase]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hEq : hbase = hCanon := Subsingleton.elim _ _
  cases hEq
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
  simp only [Functor.comp_map]
  have hWFiber : (((totalStack P).map f.op.toLoc).toFunctor.map ((nativeScalarActionApp L T).map k)).fiber =
      (totalStackMapHom P f ((nativeScalarActionApp L T).map k)).fiber := rfl
  let J_obj : ∀ (T : C), Fibre(T) → P.CoGrothendieck :=
    fun T e => ⟨(ι X T).obj e.base, e.fiber⟩
  let J_hom : ∀ {T : C} {e e' : Fibre(T)}, (e ⟶ e') → (J_obj T e ⟶ J_obj T e') :=
    fun q => ⟨(ι X _).map q.base, q.fiber⟩
  let L_P (e : Fibre(T)) :
      J_obj T' ((totalStackMapObj P f) e) ⟶ J_obj T e :=
    cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base f)
  have J_comp : ∀ {T : C} {a b c : Fibre(T)} (f : a ⟶ b) (q : b ⟶ c),
      J_hom (f ≫ q) = J_hom f ≫ J_hom q := by
    intro T a b c f q
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ((ι X T).map_comp f.base q.base) ?_
    let p : P.obj ⟨op ((ι X T).obj c.base)⟩ := c.fiber
    let qf : P.obj ⟨op ((ι X T).obj b.base)⟩ := b.fiber
    let r : P.obj ⟨op ((ι X T).obj a.base)⟩ := a.fiber
    let ff : r ⟶ (P.map ((ι X T).map f.base).op.toLoc).toFunctor.obj qf := f.fiber
    let gf : qf ⟶ (P.map ((ι X T).map q.base).op.toLoc).toFunctor.obj p := q.fiber
    change ff ≫ (P.map ((ι X T).map f.base).op.toLoc).toFunctor.map gf ≫
        ((P.mapComp ((ι X T).map q.base).op.toLoc ((ι X T).map f.base).op.toLoc).inv ≫
          P.map₂ (eqToHom (congrArg (fun u : (ι X T).obj a.base ⟶ (ι X T).obj c.base => u.op.toLoc)
            ((ι X T).map_comp f.base q.base).symm))).toNatTrans.app p =
      (ff ≫ (P.map ((ι X T).map f.base).op.toLoc).toFunctor.map gf ≫
        (P.mapComp ((ι X T).map q.base).op.toLoc ((ι X T).map f.base).op.toLoc).inv.toNatTrans.app p) ≫
        eqToHom _
    rw [Cat.Hom₂.comp_app, Category.assoc, Category.assoc]
    congr 3
    erw [PrelaxFunctor.map₂_eqToHom]
    simp only [Cat.Hom₂.eqToHom_toNatTrans, CategoryTheory.eqToHom_app]
  have J_mapHomW : ∀ {e e' : Fibre(T)} (q : e ⟶ e'),
      J_hom (totalStackMapHom P f q) ≫ L_P e' = L_P e ≫ J_hom q := by
    intro e e' q
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (cartesianLift_comp_ι_map f q.base).symm ?_
    let p : P.obj ⟨op ⟨T, e.base⟩⟩ := e.fiber
    let p' : P.obj ⟨op ⟨T, e'.base⟩⟩ := e'.fiber
    let qf : p ⟶ (P.map ((ι X T).map q.base).op.toLoc).toFunctor.obj p' := q.fiber
    change ((P.map (cartesianLift (F := X) e.base f).op.toLoc).toFunctor.map qf ≫
        (pbComp (cartesianLift (F := X) e.base f) ((ι X T).map q.base) p').inv ≫
        pbEq (cartesianLift_comp_ι_map f q.base) p' ≫
        (pbComp ((ι X T').map ((X.map f.op.toLoc).toFunctor.map q.base))
          (cartesianLift (F := X) e'.base f) p').hom) ≫
        (P.map ((ι X T').map ((X.map f.op.toLoc).toFunctor.map q.base)).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X T').map ((X.map f.op.toLoc).toFunctor.map q.base))
          (cartesianLift (F := X) e'.base f) p').inv =
      (𝟙 _ ≫ (P.map (cartesianLift (F := X) e.base f).op.toLoc).toFunctor.map qf ≫
        (pbComp (cartesianLift (F := X) e.base f) ((ι X T).map q.base) p').inv) ≫ eqToHom _
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← Category.assoc]
  have cancel_L_P : ∀ {a : Fibre(T')} {α β : a ⟶ totalStackMapObj P f ((nativeScalarActionApp L T).obj b)},
      J_hom α ≫ L_P ((nativeScalarActionApp L T).obj b) = J_hom β ≫ L_P ((nativeScalarActionApp L T).obj b) → α = β := by
    intro a α β h
    have hbase' : α.base = β.base := by
      have hx : (ι X T').map α.base ≫ cartesianLift (F := X) ((nativeScalarActionApp L T).obj b).base f =
          (ι X T').map β.base ≫ cartesianLift (F := X) ((nativeScalarActionApp L T).obj b).base f :=
        congrArg Pseudofunctor.CoGrothendieck.Hom.base h
      have hxf := Pseudofunctor.CoGrothendieck.Hom.congr hx
      change (α.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op T'⟩)).app _).inv) ≫
          (X.map (𝟙 T').op.toLoc).toFunctor.map (𝟙 _) ≫
          ((Cat.Hom.toNatIso (X.mapComp f.op.toLoc (𝟙 T').op.toLoc)).app ((nativeScalarActionApp L T).obj b).base).inv =
        ((β.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op T'⟩)).app _).inv) ≫
          (X.map (𝟙 T').op.toLoc).toFunctor.map (𝟙 _) ≫
          ((Cat.Hom.toNatIso (X.mapComp f.op.toLoc (𝟙 T').op.toLoc)).app ((nativeScalarActionApp L T).obj b).base).inv) ≫
          eqToHom rfl at hxf
      rw [CategoryTheory.Functor.map_id, eqToHom_refl, Category.comp_id] at hxf
      erw [Category.id_comp] at hxf
      exact (cancel_mono (((Cat.Hom.toNatIso (X.mapId ⟨op T'⟩)).app _).inv)).mp
        ((cancel_mono (((Cat.Hom.toNatIso (X.mapComp f.op.toLoc (𝟙 T').op.toLoc)).app ((nativeScalarActionApp L T).obj b).base).inv)).mp hxf)
    cases α with | mk αb αf =>
    cases β with | mk βb βf =>
    dsimp at hbase'
    subst hbase'
    have hpf := Pseudofunctor.CoGrothendieck.Hom.congr h
    let p : P.obj ⟨op ⟨T, ((nativeScalarActionApp L T).obj b).base⟩⟩ := ((nativeScalarActionApp L T).obj b).fiber
    let a0 : P.obj ⟨op ((ι X T').obj a.base)⟩ := a.fiber
    let αf' : a0 ⟶ (P.map ((ι X T').map αb).op.toLoc).toFunctor.obj
        ((P.map (cartesianLift (F := X) ((nativeScalarActionApp L T).obj b).base f).op.toLoc).toFunctor.obj p) := αf
    let βf' : a0 ⟶ (P.map ((ι X T').map αb).op.toLoc).toFunctor.obj
        ((P.map (cartesianLift (F := X) ((nativeScalarActionApp L T).obj b).base f).op.toLoc).toFunctor.obj p) := βf
    change αf' ≫ (P.map ((ι X T').map αb).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X T').map αb) (cartesianLift (F := X) ((nativeScalarActionApp L T).obj b).base f) p).inv =
      (βf' ≫ (P.map ((ι X T').map αb).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X T').map αb) (cartesianLift (F := X) ((nativeScalarActionApp L T).obj b).base f) p).inv) ≫
        eqToHom rfl at hpf
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at hpf
    rw [eqToHom_refl, Category.comp_id] at hpf
    have hfeq : αf' = βf' :=
      (cancel_mono (pbComp ((ι X T').map αb) (cartesianLift (F := X) ((nativeScalarActionApp L T).obj b).base f) p).inv).mp hpf
    exact congrArg (Pseudofunctor.CoGrothendieck.Hom.mk αb) hfeq
  have hJbase : ∀ {T : C} {e e' : Fibre(T)} (q : e ⟶ e'),
      (J_hom q).base = (ι X T).map q.base := fun q => rfl
  have hJfiber : ∀ {T : C} {e e' : Fibre(T)} (q : e ⟶ e'),
      (J_hom q).fiber = q.fiber := fun q => rfl
  have hJ : J_hom ((((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫ (nativeScalarRestrictionApp L f b).hom) ≫
        L_P ((nativeScalarActionApp L T).obj b) =
      J_hom ((nativeScalarRestrictionApp L f a).hom ≫ (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k) ≫
        L_P ((nativeScalarActionApp L T).obj b) := by
    calc J_hom ((((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫ (nativeScalarRestrictionApp L f b).hom) ≫
          L_P ((nativeScalarActionApp L T).obj b)
        = J_hom ((nativeScalarActionApp L T').map (((D).map f.op.toLoc).toFunctor.map k)) ≫
            J_hom (nativeScalarRestrictionApp L f b).hom ≫ L_P ((nativeScalarActionApp L T).obj b) := by
          simp only [J_comp, Functor.comp_map, Category.assoc]
      _ = J_hom (nativeScalarRestrictionApp L f a).hom ≫
            L_P ((nativeScalarActionApp L T).obj a) ≫ J_hom ((nativeScalarActionApp L T).map k) :=
          nativeScalarRestriction_naturality_fiber_coherenceFiber L f k
      _ = J_hom (nativeScalarRestrictionApp L f a).hom ≫
            J_hom (((totalStack P).map f.op.toLoc).toFunctor.map ((nativeScalarActionApp L T).map k)) ≫
            L_P ((nativeScalarActionApp L T).obj b) := by
          rw [← J_mapHomW]
          rfl
      _ = J_hom ((nativeScalarRestrictionApp L f a).hom ≫
            (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k) ≫
            L_P ((nativeScalarActionApp L T).obj b) := by
          rw [← Category.assoc, ← J_comp]
          simp only [Functor.comp_map]
  have hHom : ((((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫ (nativeScalarRestrictionApp L f b).hom) =
      ((nativeScalarRestrictionApp L f a).hom ≫ (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k) := by
    exact cancel_L_P hJ
  have hfiber := Pseudofunctor.CoGrothendieck.Hom.congr hHom
  change ((((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫ (nativeScalarRestrictionApp L f b).hom).fiber =
    (((nativeScalarRestrictionApp L f a).hom ≫
      (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).fiber ≫
      eqToHom (hbase ▸ rfl)) at hfiber
  exact hfiber

end HodgeAtoms.Stack
