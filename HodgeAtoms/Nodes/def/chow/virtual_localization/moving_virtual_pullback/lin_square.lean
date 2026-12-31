module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Functor.Basic

public noncomputable section
open CategoryTheory

namespace HodgeAtoms.Stack
universe u


set_option backward.isDefEq.respectTransparency false in
theorem linearization_comparison_square {C D : Type*} [Category* C] [Category* D]
    (P A : C ⥤ D) {X Y M : C} (e : X ≅ M) (e' : Y ≅ M) (l : P.obj M ≅ A.obj M)
    {U V U' V' : D} (p : P.obj X ⟶ U) (a : A.obj X ⟶ V) [IsIso a]
    (p' : P.obj Y ⟶ U') (a' : A.obj Y ⟶ V') (c : V ⟶ U) (c' : V' ⟶ U')
    (u : U ⟶ U') (v : V ⟶ V')
    (h : P.map e.hom ≫ l.hom ≫ A.map e.inv ≫ a ≫ c = p)
    (h' : P.map e'.hom ≫ l.hom ≫ A.map e'.inv ≫ a' ≫ c' = p')
    (hp : P.map (e.hom ≫ e'.inv) ≫ p' = p ≫ u)
    (ha : A.map (e.hom ≫ e'.inv) ≫ a' = a ≫ v) :
    v ≫ c' = c ≫ u := by
  apply (cancel_epi a).mp
  apply (cancel_epi (A.map e.inv)).mp
  apply (cancel_epi l.hom).mp
  apply (cancel_epi (P.map e.hom)).mp
  calc
    _ = P.map e.hom ≫ l.hom ≫ A.map e'.inv ≫ a' ≫ c' := by
      rw [← Category.assoc a, ← ha, Category.assoc, ← Category.assoc (A.map e.inv),
        ← A.map_comp, e.inv_hom_id_assoc]
    _ = P.map (e.hom ≫ e'.inv) ≫ p' := by
      rw [← h', ← Category.assoc (P.map (e.hom ≫ e'.inv)) (P.map e'.hom)
        (l.hom ≫ A.map e'.inv ≫ a' ≫ c'), ← P.map_comp, Category.assoc e.hom e'.inv e'.hom,
        Iso.inv_hom_id, Category.comp_id]
    _ = p ≫ u := hp
    _ = _ := by rw [← h]; simp only [Category.assoc]

end HodgeAtoms.Stack
