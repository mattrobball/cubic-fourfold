module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.vertical_label
public import HodgeAtoms.Nodes.«def».stack_layer.two_cell_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# Two-cells of a group action from labels

Let `act` and `pr` be two maps into the slice extension of the restriction of `B` to the identity
section, and let `t` be an isomorphism of their total functors in the labelled total category. If
the labels of `t` multiply like the points of a group action, then `t` gives the unit cell and the
multiplication cell of the action.
-/

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}}

section Vertical

theorem over_vertical_id {V : C} {a : Over S} (h : a.left = V) :
    (Over.forget S).IsHomLift (𝟙 V) (𝟙 a) :=
  IsHomLift.id (p := Over.forget S) h

/-- An arrow of a slice over the identity is invertible, and its inverse lies over the identity. -/
theorem over_vertical_exists_inv {V : C} {a b : Over S} (β : a ⟶ b)
    (h : (Over.forget S).IsHomLift (𝟙 V) β) :
    ∃ β' : b ⟶ a, (Over.forget S).IsHomLift (𝟙 V) β' ∧ β ≫ β' = 𝟙 a ∧ β' ≫ β = 𝟙 b := by
  have e : β.left = eqToHom (IsHomLift.domain_eq (Over.forget S) (𝟙 V) β) ≫ 𝟙 V ≫
      eqToHom (IsHomLift.codomain_eq (Over.forget S) (𝟙 V) β).symm :=
    IsHomLift.fac' (Over.forget S) (𝟙 V) β
  have hi : IsIso β.left := by rw [e]; infer_instance
  have hi' : IsIso ((Over.forget S).map β) := hi
  have hβ : IsIso β := isIso_of_reflects_iso β (Over.forget S)
  exact ⟨inv β, IsHomLift.lift_id_inv_isIso (Over.forget S) V β, IsIso.hom_inv_id β,
    IsIso.inv_hom_id β⟩

/-- Two objects of a slice with arrows over the identity to a third are connected by an arrow over
the identity. -/
theorem over_vertical_exists_of_cospan {V : C} {a b c : Over S} (β : a ⟶ c) (β' : b ⟶ c)
    (h : (Over.forget S).IsHomLift (𝟙 V) β) (h' : (Over.forget S).IsHomLift (𝟙 V) β') :
    ∃ γ : a ⟶ b, (Over.forget S).IsHomLift (𝟙 V) γ := by
  obtain ⟨β'', h'', -, -⟩ := over_vertical_exists_inv β' h'
  exact ⟨β ≫ β'', over_vertical_comp _ _ h h''⟩

variable {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

theorem totalProj_vertical_base {V : C} {x y : Z.CoGrothendieck} (f : x ⟶ y)
    (h : (totalProj Z).IsHomLift (𝟙 V) f) : (Over.forget S).IsHomLift (𝟙 V) f.base :=
  IsHomLift.of_fac' (Over.forget S) (𝟙 V) f.base
    (IsHomLift.domain_eq (totalProj Z) (𝟙 V) f) (IsHomLift.codomain_eq (totalProj Z) (𝟙 V) f)
    (IsHomLift.fac' (totalProj Z) (𝟙 V) f)

theorem totalProj_vertical_of_base {V : C} {x y : Z.CoGrothendieck} (f : x ⟶ y)
    (h : (Over.forget S).IsHomLift (𝟙 V) f.base) : (totalProj Z).IsHomLift (𝟙 V) f :=
  IsHomLift.of_fac' (totalProj Z) (𝟙 V) f
    (IsHomLift.domain_eq (Over.forget S) (𝟙 V) f.base)
    (IsHomLift.codomain_eq (Over.forget S) (𝟙 V) f.base)
    (IsHomLift.fac' (Over.forget S) (𝟙 V) f.base)

end Vertical

/-- Labels may be restricted along arrows over the identity. -/
theorem HasVerticalLabel.pull {x y : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck} {V : C} {b b' : Over S}
    {g : P.obj (op b')} {φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶ (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y} (hφ : HasVerticalLabel V g φ) (β : b ⟶ b')
    (hβ : (Over.forget S).IsHomLift (𝟙 V) β) : HasVerticalLabel V (P.map β.op g) φ := by
  obtain ⟨β', hβ', h₁, h₂⟩ := over_vertical_exists_inv β hβ
  refine hφ.of_map β' hβ' ?_
  have h := congrArg (fun k => k g) (congrArg GrpCat.Hom.hom (P.map_comp β.op β'.op))
  have h' : P.map (β' ≫ β).op g = g := by
    rw [h₂]
    exact congrArg (fun k => k g) (congrArg GrpCat.Hom.hom (P.map_id (op b')))
  exact h'.symm.trans h

/-- An arrow whose label is the unit has label the unit over any object over the test object. -/
theorem HasVerticalLabel.one_of_eq {x y : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck} {V : C} {b : Over S}
    {g : P.obj (op b)} {φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶ (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y} (hφ : HasVerticalLabel V g φ) (hg : g = 1)
    {b' : Over S} (β : b' ⟶ b) (hβ : (Over.forget S).IsHomLift (𝟙 V) β) :
    HasVerticalLabel V (1 : P.obj (op b')) φ := by
  have h := hφ.pull β hβ
  rwa [hg, map_one] at h

variable {Y X₁ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}

/-- The object of the total category given by a point and a map into the slice extension. -/
noncomputable abbrev pointTotal (a : Y ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)) (V : C) (x : Y.obj ⟨op V⟩) :
    (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck :=
  (Pseudofunctor.CoGrothendieck.map a ⋙ sliceExtensionTotalComparison (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨V, x⟩

theorem pointTotal_base_left (a : Y ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)) (V : C) (x : Y.obj ⟨op V⟩) :
    (pointTotal a V x).base.left = V :=
  ((a.app ⟨op V⟩).toFunctor.obj x).2

/-- The underlying arrow of the component of a two-cell. -/
theorem cell_base_vertical {a b : Y ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)} (γ : a ≅ b) (V : C)
    (x : Y.obj ⟨op V⟩) : ∃ β : (pointTotal a V x).base ⟶ (pointTotal b V x).base,
      (Over.forget S).IsHomLift (𝟙 V) β :=
  ⟨((γ.hom.as.app ⟨op V⟩).toNatTrans.app x).1.base,
    totalProj_vertical_base _ ((γ.hom.as.app ⟨op V⟩).toNatTrans.app x).2⟩

/-- The component of a two-cell has trivial label. -/
theorem hasVerticalLabel_cellTotal {a b : Y ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)} (γ : a ≅ b) (V : C)
    (x : Y.obj ⟨op V⟩) {b₀ : Over S} (β : (pointTotal a V x).base ⟶ b₀)
    (hβ : (Over.forget S).IsHomLift (𝟙 V) β) :
    HasVerticalLabel (x := pointTotal a V x) (y := pointTotal b V x) V (1 : P.obj (op b₀))
      (cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) γ V x) :=
  HasVerticalLabel.map ((γ.hom.as.app ⟨op V⟩).toNatTrans.app x).1
    (totalProj_vertical_base _ ((γ.hom.as.app ⟨op V⟩).toNatTrans.app x).2) β hβ

/-- An isomorphism of total functors with trivial labels comes from a two-cell. -/
theorem exists_cell_of_label_one {a b : Y ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)}
    (θ : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) a ≅ totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) b)
    (h : ∀ (V : C) (x : Y.obj ⟨op V⟩), ∃ b₀ : Over S,
      HasVerticalLabel (x := pointTotal a V x) (y := pointTotal b V x) V (1 : P.obj (op b₀))
        (θ.hom.app ⟨V, x⟩)) :
    ∃ τ : a ≅ b, ∀ (V : C) (x : Y.obj ⟨op V⟩), cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) τ V x = θ.hom.app ⟨V, x⟩ := by
  refine exists_strongTransIso_of_faithful (labelledTotalInclusion B P.singleObjSection.toFunctor) a b θ (fun x => ?_) (fun x => ?_)
  · obtain ⟨V, x⟩ := x
    obtain ⟨b₀, h₀⟩ := h V x
    obtain ⟨f, hf, hf'⟩ := h₀.exists_map_eq
    exact ⟨f, totalProj_vertical_of_base f hf, hf'⟩
  · obtain ⟨V, x⟩ := x
    obtain ⟨b₀, h₀⟩ := h V x
    have h₁ := HasVerticalLabel.inv (θ.hom_inv_id_app ⟨V, x⟩) (θ.inv_hom_id_app ⟨V, x⟩) h₀
    rw [inv_one] at h₁
    obtain ⟨f, -, hf'⟩ := h₁.exists_map_eq
    exact ⟨f, hf'⟩

/-- An isomorphism of total functors, precomposed with a map. -/
theorem exists_natIso_precomp {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {E : Type*}
    [Category* E] (I : Z.CoGrothendieck ⥤ E) {act pr : X₁ ⟶ sliceExtension Z}
    (t : totalAfter I act ≅ totalAfter I pr) (m : Y ⟶ X₁) :
    ∃ θ : totalAfter I (m ≫ act) ≅ totalAfter I (m ≫ pr), ∀ (V : C) (x : Y.obj ⟨op V⟩),
      θ.hom.app ⟨V, x⟩ = t.hom.app ⟨V, (m.app ⟨op V⟩).toFunctor.obj x⟩ := by
  obtain ⟨κ, hκ⟩ := exists_natIso_totalAfter_comp I m act
  obtain ⟨κ', hκ'⟩ := exists_natIso_totalAfter_comp I m pr
  refine ⟨κ ≪≫ Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map m) t ≪≫ κ'.symm,
    fun V x => ?_⟩
  have h' : κ'.inv.app ⟨V, x⟩ = 𝟙 _ := by
    have h := κ'.hom_inv_id_app ⟨V, x⟩
    rw [hκ'] at h
    exact (Category.id_comp _).symm.trans h
  refine (congrArg₂ (fun k l => k ≫ t.hom.app ⟨V, (m.app ⟨op V⟩).toFunctor.obj x⟩ ≫ l)
    (hκ ⟨V, x⟩) h').trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

variable {act pr : X₁ ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)}
  (t : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) act ≅ totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) pr)

/-- The unit cell of an action: it exists if the labels of `t` on unit points are trivial. -/
theorem exists_unit_cell {uX : Y ⟶ X₁} {s : Y ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)} (ηp : uX ≫ pr ≅ s)
    (h : ∀ (V : C) (x : Y.obj ⟨op V⟩), ∃ b₀ : Over S,
      HasVerticalLabel (x := pointTotal act V ((uX.app ⟨op V⟩).toFunctor.obj x))
        (y := pointTotal pr V ((uX.app ⟨op V⟩).toFunctor.obj x)) V (1 : P.obj (op b₀))
        (t.hom.app ⟨V, (uX.app ⟨op V⟩).toFunctor.obj x⟩)) :
    ∃ ηa : uX ≫ act ≅ s, ∀ (V : C) (x : Y.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηa V x =
        t.hom.app ⟨V, (uX.app ⟨op V⟩).toFunctor.obj x⟩ ≫ cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηp V x := by
  obtain ⟨θ, hθ⟩ := exists_natIso_precomp (labelledTotalInclusion B P.singleObjSection.toFunctor) t uX
  obtain ⟨κ, hκ⟩ := exists_natIso_cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηp
  have hθκ : ∀ (V : C) (x : Y.obj ⟨op V⟩), (θ ≪≫ κ).hom.app ⟨V, x⟩ =
      t.hom.app ⟨V, (uX.app ⟨op V⟩).toFunctor.obj x⟩ ≫ cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηp V x := fun V x =>
    congrArg₂ (fun k l => k ≫ l) (hθ V x) (hκ V x)
  obtain ⟨τ, hτ⟩ := exists_cell_of_label_one (a := uX ≫ act) (b := s) (θ ≪≫ κ) (fun V x => by
    obtain ⟨b₀, h₀⟩ := h V x
    refine ⟨b₀, ?_⟩
    rw [hθκ V x]
    exact h₀.comp_map ((ηp.hom.as.app ⟨op V⟩).toNatTrans.app x).1
      (totalProj_vertical_base _ ((ηp.hom.as.app ⟨op V⟩).toNatTrans.app x).2))
  exact ⟨τ, fun V x => (hτ V x).trans (hθκ V x)⟩

/-- The multiplication cell of an action: it exists if the labels of `t` are multiplicative. -/
theorem exists_mul_cell
    (pt : ∀ (V : C) (z : X₁.obj ⟨op V⟩), P.obj (op (pointTotal pr V z).base))
    (ht : ∀ (V : C) (z : X₁.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal act V z)
      (y := pointTotal pr V z) V (pt V z) (t.hom.app ⟨V, z⟩))
    {mX bX rX : Y ⟶ X₁} (ηmp : mX ≫ pr ≅ rX ≫ pr) (ηbp : bX ≫ pr ≅ rX ≫ act)
    (hmul : ∀ (V : C) (x : Y.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal pr V ((bX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal pr V ((rX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal pr V ((mX.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      P.map β₃.op (pt V ((mX.app ⟨op V⟩).toFunctor.obj x)) =
        P.map β₁.op (pt V ((bX.app ⟨op V⟩).toFunctor.obj x)) *
          P.map β₂.op (pt V ((rX.app ⟨op V⟩).toFunctor.obj x))) :
    ∃ ηma : mX ≫ act ≅ bX ≫ act, ∀ (V : C) (x : Y.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηma V x ≫ t.hom.app ⟨V, (bX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
          cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηbp V x ≫ t.hom.app ⟨V, (rX.app ⟨op V⟩).toFunctor.obj x⟩ =
        t.hom.app ⟨V, (mX.app ⟨op V⟩).toFunctor.obj x⟩ ≫ cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηmp V x := by
  obtain ⟨θm, hm⟩ := exists_natIso_precomp (labelledTotalInclusion B P.singleObjSection.toFunctor) t mX
  obtain ⟨θb, hb⟩ := exists_natIso_precomp (labelledTotalInclusion B P.singleObjSection.toFunctor) t bX
  obtain ⟨θr, hr⟩ := exists_natIso_precomp (labelledTotalInclusion B P.singleObjSection.toFunctor) t rX
  obtain ⟨κ, hκ⟩ := exists_natIso_cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηmp
  obtain ⟨κ', hκ'⟩ := exists_natIso_cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηbp
  let θ' : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) (bX ≫ act) ≅ totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) (rX ≫ pr) := θb ≪≫ κ' ≪≫ θr
  have hθ' : ∀ (V : C) (x : Y.obj ⟨op V⟩), θ'.hom.app ⟨V, x⟩ =
      t.hom.app ⟨V, (bX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
        cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηbp V x ≫ t.hom.app ⟨V, (rX.app ⟨op V⟩).toFunctor.obj x⟩ := fun V x =>
    congrArg₂ (fun k l => k ≫ l) (hb V x)
      (congrArg₂ (fun k l => k ≫ l) (hκ' V x) (hr V x))
  let θ : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) (mX ≫ act) ≅ totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) (rX ≫ pr) := θm ≪≫ κ
  have hθ : ∀ (V : C) (x : Y.obj ⟨op V⟩), θ.hom.app ⟨V, x⟩ =
      t.hom.app ⟨V, (mX.app ⟨op V⟩).toFunctor.obj x⟩ ≫ cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) ηmp V x := fun V x =>
    congrArg₂ (fun k l => k ≫ l) (hm V x) (hκ V x)
  have hlabel : ∀ (V : C) (x : Y.obj ⟨op V⟩), ∃ b₀ : Over S,
      HasVerticalLabel (x := pointTotal (mX ≫ act) V x) (y := pointTotal (bX ≫ act) V x) V
        (1 : P.obj (op b₀)) ((θ ≪≫ θ'.symm).hom.app ⟨V, x⟩) := by
    intro V x
    let b := (pointTotal pr V ((mX.app ⟨op V⟩).toFunctor.obj x)).base
    have hb₀ : b.left = V := pointTotal_base_left pr V _
    -- the comparison arrows over the identity
    obtain ⟨β₂, hβ₂⟩ : ∃ β : b ⟶ (pointTotal pr V ((rX.app ⟨op V⟩).toFunctor.obj x)).base,
        (Over.forget S).IsHomLift (𝟙 V) β := cell_base_vertical ηmp V x
    obtain ⟨γ, hγ⟩ : ∃ β : (pointTotal pr V ((bX.app ⟨op V⟩).toFunctor.obj x)).base ⟶
        (pointTotal act V ((rX.app ⟨op V⟩).toFunctor.obj x)).base,
        (Over.forget S).IsHomLift (𝟙 V) β := cell_base_vertical ηbp V x
    have ht_r := ht V ((rX.app ⟨op V⟩).toFunctor.obj x)
    have ht_b := ht V ((bX.app ⟨op V⟩).toFunctor.obj x)
    have ht_m := ht V ((mX.app ⟨op V⟩).toFunctor.obj x)
    obtain ⟨β₁, hβ₁⟩ := over_vertical_exists_of_cospan β₂
      (γ ≫ labelledArrowBase (t.hom.app ⟨V, (rX.app ⟨op V⟩).toFunctor.obj x⟩)) hβ₂
      (over_vertical_comp _ _ hγ ((hasVerticalLabel_iff _ _ _).mp ht_r).1)
    obtain ⟨β₁', hβ₁', -, -⟩ := over_vertical_exists_inv β₁ hβ₁
    have h₃ := ht_m.pull (𝟙 b) (over_vertical_id hb₀)
    have h₂ := ht_r.pull β₂ hβ₂
    have h₁ := ht_b.pull β₁ hβ₁
    have hp := (hasVerticalLabel_cellTotal ηmp V x (𝟙 b) (over_vertical_id hb₀))
    have hq := (hasVerticalLabel_cellTotal ηbp V x β₁' hβ₁')
    have H := h₃.comp hp
    have H' := h₁.comp (hq.comp h₂)
    have H'' : HasVerticalLabel (x := pointTotal (bX ≫ act) V x) (y := pointTotal (rX ≫ pr) V x)
        V _ (θ'.hom.app ⟨V, x⟩) := (hθ' V x).symm ▸ H'
    have K := HasVerticalLabel.inv (θ'.hom_inv_id_app ⟨V, x⟩) (θ'.inv_hom_id_app ⟨V, x⟩) H''
    have H₁ : HasVerticalLabel (x := pointTotal (mX ≫ act) V x) (y := pointTotal (rX ≫ pr) V x)
        V _ (θ.hom.app ⟨V, x⟩) := (hθ V x).symm ▸ H
    have M := H₁.comp K
    refine ⟨b, ?_⟩
    have hg := hmul V x b β₁ β₂ (𝟙 b) hβ₁ hβ₂ (over_vertical_id hb₀)
    rw [one_mul, mul_one, hg, mul_inv_cancel] at M
    exact M
  obtain ⟨τ, hτ⟩ := exists_cell_of_label_one (θ ≪≫ θ'.symm) hlabel
  refine ⟨τ, fun V x => ?_⟩
  rw [hτ V x, ← hθ V x, ← hθ' V x]
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (fun k => _ ≫ k) (θ'.inv_hom_id_app ⟨V, x⟩)).trans (Category.comp_id _)

end HodgeAtoms.Stack
