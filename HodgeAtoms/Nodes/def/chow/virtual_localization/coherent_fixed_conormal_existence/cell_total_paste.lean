module

public import HodgeAtoms.Nodes.«def».stack_layer.two_cell_total
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.bicategory_square_cells

/-!
# Pastings of square cells, read in the total category

The square cells here end in a slice extension. Their components are read through a faithful
functor on the total category. Two pasting identities, for a unit and for a multiplication, follow
from identities between the components.
-/

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe w w' v₁ u₁

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C}
  {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
  {E : Type*} [Category* E] (I : Pseudofunctor.CoGrothendieck Z ⥤ E)

variable {Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}

theorem cellTotal_refl (a : Y ⟶ sliceExtension Z) (V : C) (x : Y.obj ⟨op V⟩) :
    cellTotal I (Iso.refl a) V x = 𝟙 _ :=
  I.map_id _

theorem cellTotal_comp_symm {a b : Y ⟶ sliceExtension Z} (γ : a ≅ b) (V : C) (x : Y.obj ⟨op V⟩) :
    cellTotal I γ V x ≫ cellTotal I γ.symm V x = 𝟙 _ := by
  rw [← cellTotal_trans, Iso.self_symm_id, cellTotal_refl]

theorem cellTotal_symm_comp {a b : Y ⟶ sliceExtension Z} (γ : a ≅ b) (V : C) (x : Y.obj ⟨op V⟩) :
    cellTotal I γ.symm V x ≫ cellTotal I γ V x = 𝟙 _ := by
  rw [← cellTotal_trans, Iso.symm_self_id, cellTotal_refl]

variable {F F₁ F₂ X₁ X₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {i : F ⟶ sliceExtension Z} {g : F₁ ⟶ F} {j : F₁ ⟶ X₁}

/-- The component of a pasting is the composite of the components of its two cells. -/
theorem cellTotal_paste {f : X₁ ⟶ sliceExtension Z} {f₁ : X₂ ⟶ X₁} {g₁ : F₂ ⟶ F₁} {i₂ : F₂ ⟶ X₂}
    (c : g ≫ i ≅ j ≫ f) (c₁ : g₁ ≫ j ≅ i₂ ≫ f₁) (V : C) (x : F₂.obj ⟨op V⟩) :
    cellTotal I (bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c c₁) V x =
      cellTotal I c V ((g₁.app ⟨op V⟩).toFunctor.obj x) ≫
        cellTotal I (a := (g₁ ≫ j) ≫ f) (b := (i₂ ≫ f₁) ≫ f)
          (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c₁ f) V x := by
  refine (cellTotal_trans I _ _ V x).trans ?_
  refine (congrArg₂ (fun k l => k ≫ l) (I.map_id _) ((cellTotal_trans I _ _ V x).trans
    (congrArg₂ (fun k l => k ≫ l) (cellTotal_whiskerLeft I g₁ c V x)
      ((cellTotal_trans I _ _ V x).trans (congrArg₂ (fun k l => k ≫ l) (I.map_id _)
        ((cellTotal_trans I _ _ V x).trans (congrArg (fun l => _ ≫ l) (I.map_id _)))))))).trans ?_
  refine (Category.id_comp _).trans (congrArg (fun l => _ ≫ l) ?_)
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The component of a pasting, followed by a natural transformation of functors on total
categories. -/
theorem cellTotal_paste_comp {act pr : X₁ ⟶ sliceExtension Z}
    (t : totalAfter I act ⟶ totalAfter I pr) {f₁ : X₂ ⟶ X₁} {g₁ : F₂ ⟶ F₁} {i₂ : F₂ ⟶ X₂}
    (c : g ≫ i ≅ j ≫ act) (c₁ : g₁ ≫ j ≅ i₂ ≫ f₁) (V : C) (x : F₂.obj ⟨op V⟩) :
    cellTotal I (bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c c₁) V x ≫
        t.app ⟨V, ((i₂ ≫ f₁).app ⟨op V⟩).toFunctor.obj x⟩ =
      (cellTotal I c V ((g₁.app ⟨op V⟩).toFunctor.obj x) ≫
        t.app ⟨V, ((g₁ ≫ j).app ⟨op V⟩).toFunctor.obj x⟩) ≫
        cellTotal I (a := (g₁ ≫ j) ≫ pr) (b := (i₂ ≫ f₁) ≫ pr)
          (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c₁ pr) V x := by
  refine (congrArg (fun k => k ≫ _) (cellTotal_paste I c c₁ V x)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun k => _ ≫ k) (cellTotal_whiskerRight_comp I t c₁ V x)).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The unit identity for pastings: it holds if `t` compares the two unit cells, and if the cell
`fix` followed by `t` is the cell `before` on unit points. -/
theorem paste_unit_eq [I.Faithful] {act pr : X₁ ⟶ sliceExtension Z}
    (t : totalAfter I act ⟶ totalAfter I pr) {uF : F ⟶ F₁} {uX : sliceExtension Z ⟶ X₁}
    (before : g ≫ i ≅ j ≫ pr) (fix : g ≫ i ≅ j ≫ act) (cu : uF ≫ j ≅ i ≫ uX)
    {s : sliceExtension Z ⟶ sliceExtension Z} (ηp : uX ≫ pr ≅ s) (ηa : uX ≫ act ≅ s)
    (hη : ∀ (V : C) (x : (sliceExtension Z).obj ⟨op V⟩),
      cellTotal I ηa V x = t.app ⟨V, (uX.app ⟨op V⟩).toFunctor.obj x⟩ ≫ cellTotal I ηp V x)
    (hρ : ∀ (V : C) (x : F.obj ⟨op V⟩),
      cellTotal I fix V ((uF.app ⟨op V⟩).toFunctor.obj x) ≫
          t.app ⟨V, ((uF ≫ j).app ⟨op V⟩).toFunctor.obj x⟩ =
        cellTotal I before V ((uF.app ⟨op V⟩).toFunctor.obj x)) :
    bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) before cu ≪≫ Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) i ηp =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) fix cu ≪≫ Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) i ηa := by
  refine cellTotal_ext I _ _ fun V x => ?_
  have hl := (cellTotal_trans I (bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) before cu)
    (Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) i ηp) V x).trans
    (congrArg₂ (fun k l => k ≫ l) (cellTotal_paste I before cu V x)
      (cellTotal_whiskerLeft I i ηp V x))
  have hr := (cellTotal_trans I (bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) fix cu)
    (Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) i ηa) V x).trans
    (congrArg (fun l => _ ≫ l) ((cellTotal_whiskerLeft I i ηa V x).trans
      (hη V ((i.app ⟨op V⟩).toFunctor.obj x))))
  refine hl.trans (Eq.trans ?_ hr.symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (fun k => k ≫ _) ?_
  refine Eq.trans ?_ (cellTotal_paste_comp I t fix cu V x).symm
  exact congrArg (fun k => k ≫ _) (hρ V x).symm

section Mul

variable {Q Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {act pr : X₁ ⟶ sliceExtension Z} (t : totalAfter I act ≅ totalAfter I pr)
  (before : g ≫ i ≅ j ≫ pr) (fix : g ≫ i ≅ j ≫ act)

/-- The automorphism of the image of a point that measures the difference of `fix` and `before`
along the comparison `t`. -/
noncomputable abbrev cellDefect (V : C) (x : F₁.obj ⟨op V⟩) :
    (totalAfter I (g ≫ i)).obj ⟨V, x⟩ ⟶ (totalAfter I (g ≫ i)).obj ⟨V, x⟩ :=
  (cellTotal I fix V x ≫ t.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj x⟩) ≫
    cellTotal I before.symm V x

theorem cellDefect_comp_before (V : C) (x : F₁.obj ⟨op V⟩) :
    cellDefect I t before fix V x ≫ cellTotal I before V x =
      cellTotal I fix V x ≫ t.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj x⟩ := by
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (fun k => _ ≫ k) (cellTotal_symm_comp I before V x)).trans (Category.comp_id _)

/-- The cancellation behind the multiplication identity. -/
private theorem mul_cancel {T : Type*} [Category* T] {R M B' R₁ M₁ B₁ N : T}
    (e₁ : R ⟶ M) (e₁' : M ⟶ R) (h₁ : e₁' ≫ e₁ = 𝟙 _) (e₂ : R ⟶ B') (e₂' : B' ⟶ R)
    (h₂ : e₂' ≫ e₂ = 𝟙 _) (e₃ : B' ⟶ M) (sm : M ⟶ M) (sb : B' ⟶ B') (sr : R ⟶ R)
    (hs : e₃ ≫ sm ≫ e₁' = sb ≫ e₂' ≫ sr)
    (bm : M ⟶ M₁) (bb : B' ⟶ B₁) (br : R ⟶ R₁) (cm : M₁ ⟶ N) (cb : B₁ ⟶ N) (cr : R₁ ⟶ N)
    (hm : e₁ ≫ bm ≫ cm = br ≫ cr) (hb : e₂ ≫ bb ≫ cb = sr ≫ br ≫ cr) :
    e₃ ≫ (sm ≫ bm) ≫ cm = (sb ≫ bb) ≫ cb := by
  have hm' : bm ≫ cm = e₁' ≫ br ≫ cr := by rw [← hm, reassoc_of% h₁]
  have hb' : bb ≫ cb = e₂' ≫ sr ≫ br ≫ cr := by rw [← hb, reassoc_of% h₂]
  rw [Category.assoc, Category.assoc, hm', hb']
  simpa only [Category.assoc] using congrArg (fun k => k ≫ br ≫ cr) hs

/-- The assembly of the components in the multiplication identity. -/
private theorem mul_assemble {T : Type*} [Category* T]
    {R M B' R₁ M₁ B₁ Am Ab Ar Tm Tb Tr : T}
    {e₁ : R ⟶ M} {e₁' : M ⟶ R} (h₁ : e₁' ≫ e₁ = 𝟙 _) {e₂ : R ⟶ B'} {e₂' : B' ⟶ R}
    (h₂ : e₂' ≫ e₂ = 𝟙 _) {e₃ : B' ⟶ M} {sm : M ⟶ M} {sb : B' ⟶ B'} {sr : R ⟶ R}
    (hs : e₃ ≫ sm ≫ e₁' = sb ≫ e₂' ≫ sr)
    {bm : M ⟶ M₁} {bb : B' ⟶ B₁} {br : R ⟶ R₁} {fm : M ⟶ M₁} {fb : B' ⟶ B₁} {fr : R ⟶ R₁}
    (hfm : sm ≫ bm = fm) (hfb : sb ≫ bb = fb) (hfr : sr ≫ br = fr)
    {Pm : M ⟶ Am} {Pb : B' ⟶ Ab} {Pr : R ⟶ Ar} {tm : Am ⟶ Tm} {tb : Ab ⟶ Tb} {tr : Ar ⟶ Tr}
    {wm : M₁ ⟶ Tm} {wb : B₁ ⟶ Tb} {wr : R₁ ⟶ Tr}
    (hcm : Pm ≫ tm = fm ≫ wm) (hcb : Pb ≫ tb = fb ≫ wb) (hcr : Pr ≫ tr = fr ≫ wr)
    {a : Am ⟶ Ab} {β : Tb ⟶ Ar} {c : Tm ⟶ Tr} (hη : a ≫ tb ≫ β ≫ tr = tm ≫ c)
    (hM : e₁ ≫ (bm ≫ wm) ≫ c = br ≫ wr) (hB : e₂ ≫ (bb ≫ wb) ≫ β = Pr)
    [Mono tb] [Mono β] [Mono tr] {L : B' ⟶ Ab} (hL : L = e₃ ≫ Pm ≫ a) : L = Pb := by
  have key := mul_cancel e₁ e₁' h₁ e₂ e₂' h₂ e₃ sm sb sr hs bm bb br (wm ≫ c) (wb ≫ β ≫ tr) wr
    (by simpa only [Category.assoc] using hM)
    (by
      rw [reassoc_of% hfr, ← hcr, ← hB]
      simp only [Category.assoc])
  rw [hfm, hfb] at key
  have hl : L ≫ tb ≫ β ≫ tr = e₃ ≫ fm ≫ wm ≫ c := by
    rw [hL, Category.assoc, Category.assoc, hη, reassoc_of% hcm]
  have hr : Pb ≫ tb ≫ β ≫ tr = fb ≫ wb ≫ β ≫ tr := by rw [reassoc_of% hcb]
  have h := (hl.trans key).trans hr.symm
  exact (cancel_mono (tb ≫ β ≫ tr)).mp h

/-- The multiplication identity for pastings: it holds if the defect of `fix` is multiplicative. -/
theorem paste_mul_eq [I.Faithful] {mF bF rF : Q ⟶ F₁} {mX bX rX : Q' ⟶ X₁} {J : Q ⟶ Q'}
    (cm : mF ≫ j ≅ J ≫ mX) (cb : bF ≫ j ≅ J ≫ bX) (cr : rF ≫ j ≅ J ≫ rX)
    (ε₁ : (rF ≫ g) ≫ i ≅ (mF ≫ g) ≫ i) (ε₂ : (rF ≫ g) ≫ i ≅ (bF ≫ g) ≫ i)
    (ε₃ : (bF ≫ g) ≫ i ≅ (mF ≫ g) ≫ i)
    (ηmp : mX ≫ pr ≅ rX ≫ pr) (ηbp : bX ≫ pr ≅ rX ≫ act) (ηma : mX ≫ act ≅ bX ≫ act)
    (hmr : ε₁ ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) before cm ≪≫
      Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηmp = bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) before cr)
    (hbr : ε₂ ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) before cb ≪≫
      Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηbp = bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) fix cr)
    (hη : ∀ (V : C) (x : Q'.obj ⟨op V⟩),
      cellTotal I ηma V x ≫ t.hom.app ⟨V, (bX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
          cellTotal I ηbp V x ≫ t.hom.app ⟨V, (rX.app ⟨op V⟩).toFunctor.obj x⟩ =
        t.hom.app ⟨V, (mX.app ⟨op V⟩).toFunctor.obj x⟩ ≫ cellTotal I ηmp V x)
    (hσ : ∀ (V : C) (x : Q.obj ⟨op V⟩),
      cellTotal I ε₃ V x ≫
          cellDefect I t before fix V ((mF.app ⟨op V⟩).toFunctor.obj x) ≫
          cellTotal I ε₁.symm V x =
        cellDefect I t before fix V ((bF.app ⟨op V⟩).toFunctor.obj x) ≫
          cellTotal I ε₂.symm V x ≫
          cellDefect I t before fix V ((rF.app ⟨op V⟩).toFunctor.obj x)) :
    ε₃ ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) fix cm ≪≫ Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηma =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) fix cb := by
  refine cellTotal_ext I _ _ fun V x => ?_
  let y := (J.app ⟨op V⟩).toFunctor.obj x
  have hL := (cellTotal_trans I ε₃ (bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) fix cm ≪≫
    Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηma) V x).trans (congrArg (fun k => _ ≫ k)
      ((cellTotal_trans I (bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) fix cm)
        (Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηma) V x).trans
          (congrArg (fun k => _ ≫ k) (cellTotal_whiskerLeft I J ηma V x))))
  have hM := ((cellTotal_trans I ε₁ (bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) before cm ≪≫
    Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηmp) V x).trans (congrArg (fun k => _ ≫ k)
      ((cellTotal_trans I (bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) before cm)
        (Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηmp) V x).trans
          (congrArg₂ (fun k l => k ≫ l) (cellTotal_paste I before cm V x)
            (cellTotal_whiskerLeft I J ηmp V x))))).symm.trans
              ((congrArg (fun k => cellTotal I k V x) hmr).trans (cellTotal_paste I before cr V x))
  have hB := ((cellTotal_trans I ε₂ (bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) before cb ≪≫
    Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηbp) V x).trans (congrArg (fun k => _ ≫ k)
      ((cellTotal_trans I (bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) before cb)
        (Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηbp) V x).trans
          (congrArg₂ (fun k l => k ≫ l) (cellTotal_paste I before cb V x)
            (cellTotal_whiskerLeft I J ηbp V x))))).symm.trans
              (congrArg (fun k => cellTotal I k V x) hbr)
  have hcm := cellTotal_paste_comp I t.hom fix cm V x
  have hcb := cellTotal_paste_comp I t.hom fix cb V x
  have hcr := cellTotal_paste_comp I t.hom fix cr V x
  have hmono : Mono (cellTotal I ηbp V y) :=
    ⟨fun a b h => by
      have h' := congrArg (fun k => k ≫ cellTotal I ηbp.symm V y) h
      simpa only [Category.assoc, cellTotal_comp_symm, Category.comp_id] using h'⟩
  exact mul_assemble (cellTotal_symm_comp I ε₁ V x) (cellTotal_symm_comp I ε₂ V x) (hσ V x)
    (cellDefect_comp_before I t before fix V _) (cellDefect_comp_before I t before fix V _)
    (cellDefect_comp_before I t before fix V _) hcm hcb hcr (hη V y) hM hB hL

end Mul

end HodgeAtoms
