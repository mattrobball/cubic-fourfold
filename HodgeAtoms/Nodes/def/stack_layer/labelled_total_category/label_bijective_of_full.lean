module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp

/-!
# Labels and arrows from a fully faithful chart
-/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

private theorem inv_comp_eq_iff {T : Type*} [Category* T] {a b c d : T} (n : b ⟶ c) [IsIso n]
    (f : a ⟶ b) [IsIso f] (m : c ⟶ d) [IsIso m] (k : a ⟶ d) [IsIso k] :
    inv n ≫ inv f = m ≫ inv k ↔ f ≫ n ≫ m = k := by
  constructor
  · intro h
    rw [← IsIso.inv_comp, IsIso.eq_comp_inv, IsIso.inv_comp_eq, Category.assoc] at h
    exact h.symm
  · rintro rfl
    simp

private theorem groth_mk_eq_iff {C : Type*} [Category* C] {F : LocallyDiscrete C ⥤ᵖ Cat}
    {a b : F.Grothendieck} (β : a.base ⟶ b.base)
    (p p' : (F.map β.toLoc).toFunctor.obj a.fiber ⟶ b.fiber) :
    (⟨β, p⟩ : a ⟶ b) = ⟨β, p'⟩ ↔ p = p' := by
  constructor
  · intro h
    injection h
  · rintro rfl
    rfl

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}

local notation "Lab(" P ")" => Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "Pr(" P ")" => Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "Pt(" P ", " U ")" => (P).singleObjSection.toFunctor.obj (op U)

/-- Let `q` be a transformation from a pseudofunctor on the labelled category of `P` to one without
labels, both with groupoid fibres. If the functor of total categories given by `q`, which forgets the
labels, is full and faithful, then the arrows between the images of two points over `U` are given by
exactly one label and arrow to the translate. -/
theorem label_bijective_of_fullyFaithful {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}} (q : B ⟶ Pr(P).toPseudofunctor.comp K)
    (full : (Pseudofunctor.Grothendieck.map q ⋙ grothendieckPrecomp Pr(P) K).Full)
    (faithful : (Pseudofunctor.Grothendieck.map q ⋙ grothendieckPrecomp Pr(P) K).Faithful)
    (U : C) (hB : IsGroupoid (B.obj ⟨Pt(P, U)⟩)) (hK : IsGroupoid (K.obj ⟨op U⟩))
    (x y : B.obj ⟨Pt(P, U)⟩) :
    Function.Bijective (fun v : Σ g : P.obj (op U),
        x ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
      (show (q.app ⟨Pt(P, U)⟩).toFunctor.obj x ⟶ (q.app ⟨Pt(P, U)⟩).toFunctor.obj y from
        (q.app ⟨Pt(P, U)⟩).toFunctor.map v.2 ≫
          (q.naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
            (K.mapId ⟨op U⟩).hom.toNatTrans.app ((q.app ⟨Pt(P, U)⟩).toFunctor.obj y))) := by
  let Qo : B.obj ⟨Pt(P, U)⟩ → K.obj ⟨op U⟩ := fun z => (q.app ⟨Pt(P, U)⟩).toFunctor.obj z
  let X : B.Grothendieck := ⟨Pt(P, U), x⟩
  let Y : B.Grothendieck := ⟨Pt(P, U), y⟩
  let Φ := Pseudofunctor.Grothendieck.map q ⋙ grothendieckPrecomp Pr(P) K
  let arrow : (Σ g : P.obj (op U), x ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y) →
      (Y ⟶ X) := fun v => ⟨singleObjSectionLabel (op U) v.1, inv v.2⟩
  have isoK : ∀ {a b : K.obj ⟨op U⟩} (k : a ⟶ b), IsIso k := fun k => hK.all_isIso k
  let target : (Qo x ⟶ Qo y) → (Φ.obj Y ⟶ Φ.obj X) := fun k =>
    ⟨𝟙 (op U), (K.mapId ⟨op U⟩).hom.toNatTrans.app (Qo y) ≫ @inv _ _ _ _ k (isoK k)⟩
  have target_inj : Function.Injective target := by
    intro k k' h
    have h' : (K.mapId ⟨op U⟩).hom.toNatTrans.app (Qo y) ≫ inv k =
        (K.mapId ⟨op U⟩).hom.toNatTrans.app (Qo y) ≫ inv k' := by
      injection h
    exact IsIso.inv_eq_inv.mp ((cancel_epi _).mp h')
  have arrow_inj : Function.Injective arrow := by
    rintro ⟨g, a⟩ ⟨g', a'⟩ h
    injection h with h₁ h₂
    have h₃ : g = g' := by
      injection h₁
    subst h₃
    have h₄ : inv a = inv a' := eq_of_heq h₂
    rw [IsIso.inv_eq_inv.mp h₄]
  have key : ∀ (g : P.obj (op U))
      (a : x ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y) (k : Qo x ⟶ Qo y),
      Φ.map (arrow ⟨g, a⟩) = target k ↔
        (show Qo x ⟶ Qo y from (q.app ⟨Pt(P, U)⟩).toFunctor.map a ≫
          (q.naturality (singleObjSectionLabel (op U) g).toLoc).hom.toNatTrans.app y ≫
            (K.mapId ⟨op U⟩).hom.toNatTrans.app ((q.app ⟨Pt(P, U)⟩).toFunctor.obj y)) = k := by
    intro g a k
    let N := q.naturality (singleObjSectionLabel (op U) g).toLoc
    have e₂ : N.inv.toNatTrans.app y = inv (N.hom.toNatTrans.app y) :=
      IsIso.eq_inv_of_hom_inv_id (Cat.Hom.hom_inv_id_toNatTrans_app N y)
    have e₃ : (q.app ⟨Pt(P, U)⟩).toFunctor.map (inv a) = inv ((q.app ⟨Pt(P, U)⟩).toFunctor.map a) :=
      Functor.map_inv _ _
    have e₁ : Φ.map (arrow ⟨g, a⟩) = target k ↔
        N.inv.toNatTrans.app y ≫ (q.app ⟨Pt(P, U)⟩).toFunctor.map (inv a) =
          (K.mapId ⟨op U⟩).hom.toNatTrans.app (Qo y) ≫ inv k :=
      groth_mk_eq_iff (a := Φ.obj Y) (b := Φ.obj X) (𝟙 (op U)) _ _
    refine e₁.trans ?_
    rw [e₂, e₃]
    exact inv_comp_eq_iff _ _ _ _
  constructor
  · rintro ⟨g, a⟩ ⟨g', a'⟩ h
    refine arrow_inj (Φ.map_injective ?_)
    exact ((key g a _).mpr h).trans ((key g' a' _).mpr rfl).symm
  · intro k
    obtain ⟨⟨⟨b, g⟩, f⟩, hφ⟩ := Φ.map_surjective (target k)
    have hb : b = 𝟙 (op U) := congrArg Pseudofunctor.Grothendieck.Hom.base hφ
    subst hb
    let f' : (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y ⟶ x := f
    refine ⟨⟨g, inv f'⟩, (key g (inv f') k).mp (Eq.trans ?_ hφ)⟩
    refine congrArg Φ.map ?_
    change (⟨singleObjSectionLabel (op U) g, inv (inv f')⟩ : Y ⟶ X) =
      ⟨singleObjSectionLabel (op U) g, f'⟩
    rw [IsIso.inv_inv]

end HodgeAtoms.Stack
