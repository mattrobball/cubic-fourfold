module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp

public section
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe v u v₂ u₂ w w'

/-- An arrow over a base isomorphism is invertible when the fibres are groupoids. -/
theorem grothendieckIsoOfBaseIso {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete C ⥤ᵖ Cat.{v₂, u₂}} (hQ : ∀ c, IsGroupoid (Q.obj ⟨c⟩))
    {x y : Q.Grothendieck} (f : x ⟶ y) (hf : IsIso f.base) : IsIso f := by
  have split {a b : Q.Grothendieck} (m : a ⟶ b) (hm : IsIso m.base) :
      ∃ n : b ⟶ a, n.base = inv m.base ∧ m ≫ n = 𝟙 a := by
    let k := inv m.base
    have h : m.base ≫ k = 𝟙 _ := IsIso.hom_inv_id _
    let d := (Q.mapComp m.base.toLoc k.toLoc).hom.toNatTrans.app a.fiber ≫
      (Q.map k.toLoc).toFunctor.map m.fiber
    have hi : IsGroupoid (Q.obj ⟨a.base⟩) := hQ _
    have e : (Q.map (𝟙 a.base).toLoc).toFunctor.obj a.fiber =
        (Q.map (m.base ≫ k).toLoc).toFunctor.obj a.fiber :=
      congrArg (fun l : a.base ⟶ a.base => (Q.map l.toLoc).toFunctor.obj a.fiber) h.symm
    refine ⟨⟨k, inv d ≫ eqToHom e.symm ≫ (𝟙 a : a ⟶ a).fiber⟩, rfl, ?_⟩
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ h ?_
    change eqToHom e ≫ _ ≫ _ ≫ inv d ≫ eqToHom e.symm ≫ _ = _
    erw [← Category.assoc _ _ (inv d ≫ _)]
    change eqToHom e ≫ d ≫ inv d ≫ _ = _
    erw [IsIso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  obtain ⟨n, hn, h⟩ := split f hf
  obtain ⟨g, _, h'⟩ := split n (by rw [hn]; infer_instance)
  have hg : g = f := by rw [← Category.id_comp g, ← h, Category.assoc, h', Category.comp_id]
  exact ⟨⟨n, h, hg ▸ h'⟩⟩

/-- Two evaluations over the same base isomorphisms give a vertical natural comparison. -/
theorem verticalOfCommonChart {C : Type u} [Category.{v} C] {D : Type w} [Category.{w'} D]
    {Q : LocallyDiscrete C ⥤ᵖ Cat.{v₂, u₂}} (hQ : ∀ c, IsGroupoid (Q.obj ⟨c⟩))
    {F H : D ⥤ Q.Grothendieck} (z : D → Q.Grothendieck)
    (r : ∀ {x y : D}, (x ⟶ y) → (z x ⟶ z y))
    (a : ∀ x, z x ⟶ F.obj x) (b : ∀ x, z x ⟶ H.obj x)
    (ha : ∀ {x y : D} (f : x ⟶ y), a x ≫ F.map f = r f ≫ a y)
    (hb : ∀ {x y : D} (f : x ⟶ y), b x ≫ H.map f = r f ≫ b y)
    (he : ∀ x, (F.obj x).base = (H.obj x).base)
    (hi : ∀ x, IsIso (a x).base)
    (hv : ∀ x, (b x).base = (a x).base ≫ eqToHom (he x)) :
    ∃ η : F ⟶ H, ∀ x, (η.app x).base = eqToHom (he x) := by
  have ia (x : D) := grothendieckIsoOfBaseIso hQ (a x) (hi x)
  refine ⟨⟨fun x => inv (a x) ≫ b x, ?_⟩, ?_⟩
  · intro x y f
    rw [← cancel_epi (a x), ← Category.assoc, ha, Category.assoc,
      IsIso.hom_inv_id_assoc, Category.assoc, IsIso.hom_inv_id_assoc, hb]
  · intro x
    have h := congrArg Pseudofunctor.Grothendieck.Hom.base (IsIso.inv_hom_id (a x))
    change (inv (a x)).base ≫ (a x).base = 𝟙 _ at h
    change (inv (a x)).base ≫ (b x).base = _
    rw [hv, ← Category.assoc, h, Category.id_comp]

end HodgeAtoms.Stack
