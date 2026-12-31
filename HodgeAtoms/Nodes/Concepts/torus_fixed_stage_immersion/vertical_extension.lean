module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

universe w z

variable {B : Type*} [Category* B] {P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}
  [∀ b, IsGroupoid (P.obj b)]

/-- An arrow inducing faithful transport cancels on parallel arrows over the same base. -/
theorem groth_cancel_faithful {a b c : Pseudofunctor.Grothendieck P}
    (f : b ⟶ c) (hf : (P.map f.base.toLoc).toFunctor.Faithful)
    (g g' : a ⟶ b) (hb : g.base = g'.base) (h : g ≫ f = g' ≫ f) : g = g' := by
  rcases g with ⟨gb, gf⟩
  rcases g' with ⟨gb', gf'⟩
  dsimp only at hb
  subst hb
  have hc := Pseudofunctor.Grothendieck.Hom.congr h
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, eqToHom_refl] at hc
  erw [Category.id_comp] at hc
  have he : gf = gf' := (P.map f.base.toLoc).toFunctor.map_injective
    ((cancel_mono f.fiber).1 ((cancel_epi _).1 hc))
  rw [he]

/-- A vertical arrow at a distinguished object extends to a transformation if all arrows
from it are specializations of one arrow, with a faithful specialization at the identity. -/
theorem groth_vertical_of_universal {J : Type*} [Category* J] {o a : J}
    (r : ∀ j, o ⟶ j) (hr : r o = 𝟙 o) (d : o ⟶ a) (s : a ⟶ o)
    (hrs : r a ≫ s = 𝟙 o) (hds : d ≫ s = 𝟙 o)
    (fac : ∀ (j : J) (m : o ⟶ j), ∃ p : a ⟶ j, r a ≫ p = r j ∧ d ≫ p = m)
    (L M : J ⥤ Pseudofunctor.Grothendieck P)
    (h : L ⋙ Pseudofunctor.Grothendieck.forget P = M ⋙ Pseudofunctor.Grothendieck.forget P)
    (hs : (P.map (M.map s).base.toLoc).toFunctor.Faithful)
    (δ : L.obj o ⟶ M.obj o) (hδ : δ.base = eqToHom (Functor.congr_obj h o)) :
    ∃ ξ : L ⟶ M, (∀ j, (ξ.app j).base = eqToHom (Functor.congr_obj h j)) ∧ ξ.app o = δ := by
  have hb : ∀ {j k : J} (m : j ⟶ k), (L.map m).base ≫ eqToHom (Functor.congr_obj h k) =
      eqToHom (Functor.congr_obj h j) ≫ (M.map m).base := by
    intro j k m
    exact (congrArg (· ≫ eqToHom (Functor.congr_obj h k)) (Functor.congr_hom h m)).trans
      (by simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]; rfl)
  have fill := fun j => groth_existsUnique_vertical (L.map (r j)) (δ ≫ M.map (r j))
    (Functor.congr_obj h j) ((hb (r j)).trans (congrArg (· ≫ (M.map (r j)).base) hδ.symm))
  choose v hv hu using fill
  have vo : v o = δ := by
    symm
    exact hu o δ ⟨hδ, by rw [hr, L.map_id, M.map_id, Category.id_comp, Category.comp_id]⟩
  have base : ∀ {j k : J} (m : j ⟶ k),
      (L.map m ≫ v k).base = (v j ≫ M.map m).base := fun {j k} m =>
    (congrArg ((L.map m).base ≫ ·) (hv k).1).trans
      ((hb m).trans (congrArg (· ≫ (M.map m).base) (hv j).1.symm))
  have nat : ∀ {j k : J} (m : j ⟶ k), r j ≫ m = r k →
      L.map m ≫ v k = v j ≫ M.map m := by
    intro j k m hm
    refine groth_cancel (L.map (r j)) _ _ (base m) ?_
    rw [← Category.assoc, ← L.map_comp, hm, (hv k).2, ← Category.assoc, (hv j).2,
      Category.assoc, ← M.map_comp, hm]
  have hd : L.map d ≫ v a = v o ≫ M.map d := by
    refine groth_cancel_faithful (M.map s) hs _ _ (base d) ?_
    rw [Category.assoc, ← nat s (hrs.trans hr.symm), ← Category.assoc, ← L.map_comp, hds,
      L.map_id, Category.id_comp, Category.assoc, ← M.map_comp, hds, M.map_id, Category.comp_id]
  have all : ∀ (j : J) (m : o ⟶ j), L.map m ≫ v j = v o ≫ M.map m := by
    intro j m
    obtain ⟨p, hp, rfl⟩ := fac j m
    rw [L.map_comp, M.map_comp, Category.assoc, nat p hp, ← Category.assoc, hd, Category.assoc]
  refine ⟨⟨v, ?_⟩, fun j => (hv j).1, vo⟩
  intro j k m
  refine groth_cancel (L.map (r j)) _ _ (base m) ?_
  rw [← Category.assoc, ← L.map_comp, all, M.map_comp, ← Category.assoc (L.map (r j)), all j, Category.assoc]

end HodgeAtoms.Stack
