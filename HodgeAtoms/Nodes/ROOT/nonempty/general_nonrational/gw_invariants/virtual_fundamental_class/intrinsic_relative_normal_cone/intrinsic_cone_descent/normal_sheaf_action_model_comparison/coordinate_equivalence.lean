module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Types.Basic

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w

/-- Two faithful projections whose morphisms are exactly the morphisms
respecting a presheaf coordinate present equivalent categories over the base.
On the target side assume strict representatives, so the triangle is strict. -/
theorem equivalence_of_section_coordinates {A B X : Type*} [Category* A] [Category* B] [Category* X]
    (P : A ⥤ X) (Q : B ⥤ X) [P.Faithful] [Q.Faithful] (R : Xᵒᵖ ⥤ Type w)
    (c : ∀ a, R.obj (op (P.obj a))) (d : ∀ b, R.obj (op (Q.obj b)))
    (hc : ∀ {a a'} (f : P.obj a ⟶ P.obj a'),
      R.map f.op (c a') = c a ↔ ∃ g : a ⟶ a', P.map g = f)
    (hd : ∀ {b b'} (f : Q.obj b ⟶ Q.obj b'),
      R.map f.op (d b') = d b ↔ ∃ g : b ⟶ b', Q.map g = f)
    (ha : ∀ x (s : R.obj (op x)), ∃ a, ∃ e : P.obj a ≅ x, R.map e.hom.op s = c a)
    (hb : ∀ x (s : R.obj (op x)), ∃ b, ∃ e : Q.obj b = x, R.map (eqToHom e).op s = d b) :
    ∃ E : A ≌ B, ∃ h : E.functor ⋙ Q = P,
      ∀ a, R.map (eqToHom (congrArg (fun F => F.obj a) h)).op (c a) = d (E.functor.obj a) := by
  choose obj he hs using fun a => hb (P.obj a) (c a)
  let e (a : A) := eqToIso (he a)
  have eq (a : A) : R.map (e a).hom.op (c a) = d (obj a) := hs a
  have inv (a : A) : R.map (e a).inv.op (d (obj a)) = c a := by
    rw [← eq, ← ConcreteCategory.comp_apply, ← R.map_comp, ← op_comp,
      Iso.inv_hom_id, op_id, R.map_id]
    rfl
  have lifts (a a' : A) (f : a ⟶ a') :
      ∃ g : obj a ⟶ obj a', Q.map g = (e a).hom ≫ P.map f ≫ (e a').inv := by
    apply (hd _).mp
    have hf := (hc (P.map f)).mpr ⟨f, rfl⟩
    simp only [op_comp, R.map_comp, ConcreteCategory.comp_apply, inv, hf, eq]
  choose m hm using lifts
  let F : A ⥤ B := {
    obj := obj
    map := fun {a a'} f => m a a' f
    map_id := by
      intro a
      apply Q.map_injective
      rw [hm, P.map_id, Category.id_comp, Iso.hom_inv_id, Q.map_id]
    map_comp := by
      intro a b t f g
      apply Q.map_injective
      rw [hm, Q.map_comp, hm, hm, P.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc] }
  have ht : F ⋙ Q = P := by
    refine Functor.ext he ?_
    intro a b f
    exact hm a b f
  have : F.Faithful := by
    constructor
    intro a b f g h
    apply P.map_injective
    rw [← ht, Functor.comp_map, Functor.comp_map, h]
  have : F.Full := by
    constructor
    intro a b g
    change obj a ⟶ obj b at g
    have h : R.map ((e a).inv ≫ Q.map g ≫ (e b).hom).op (c b) = c a := by
      have hg := (hd (Q.map g)).mpr ⟨g, rfl⟩
      simp only [op_comp, R.map_comp, ConcreteCategory.comp_apply, eq, hg, inv]
    obtain ⟨f,hf⟩ := (hc _).mp h
    refine ⟨f, Q.map_injective ?_⟩
    change Q.map (m a b f) = _
    rw [hm, hf]
    simp
  have : F.EssSurj := by
    constructor
    intro b
    obtain ⟨a,i,hi⟩ := ha _ (d b)
    let j := e a ≪≫ i
    have hj : R.map j.hom.op (d b) = d (obj a) := by
      simp only [j, Iso.trans_hom, op_comp, R.map_comp, ConcreteCategory.comp_apply, hi, eq]
    have hk : R.map j.inv.op (d (obj a)) = d b := by
      rw [← hj, ← ConcreteCategory.comp_apply, ← R.map_comp, ← op_comp,
        Iso.inv_hom_id, op_id, R.map_id]
      rfl
    obtain ⟨f,hf⟩ := (hd _).mp hj
    obtain ⟨g,hg⟩ := (hd _).mp hk
    exact ⟨a, ⟨⟨f, g, Q.map_injective (by rw [Q.map_comp, hf, hg, j.hom_inv_id, Q.map_id]),
      Q.map_injective (by rw [Q.map_comp, hg, hf, j.inv_hom_id, Q.map_id])⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence, ht, hs⟩

end HodgeAtoms.Stack
