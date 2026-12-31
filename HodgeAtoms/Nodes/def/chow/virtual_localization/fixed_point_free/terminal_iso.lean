module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- A vertical arrow at the terminal test object extends to a vertical natural
isomorphism between lifts of a category fibred in groupoids. -/
theorem exists_vertical_iso_of_terminal
    {C D : Type*} [Category* C] [Category* D] (P : D ⥤ C) [P.IsFiberedInGroupoids]
    {M : Type*} [Category* M] (K : M ⥤ C)
    (X Y : M ⥤ D) (hX : X ⋙ P = K) (hY : Y ⋙ P = K)
    {o : M} (ho : IsTerminal o) (a : X.obj o ⟶ Y.obj o)
    (ha : P.IsHomLift (𝟙 (K.obj o)) a) :
    ∃ e : X ≅ Y, (∀ c, P.IsHomLift (𝟙 (K.obj c)) (e.hom.app c)) ∧ e.hom.app o = a := by
  have h₁ {c d : M} (f : c ⟶ d) : P.IsHomLift (K.map f) (X.map f) :=
    IsHomLift.of_fac' P (K.map f) _ (Functor.congr_obj hX c) (Functor.congr_obj hX d)
      (Functor.congr_hom hX f)
  have h₂ {c d : M} (f : c ⟶ d) : P.IsHomLift (K.map f) (Y.map f) :=
    IsHomLift.of_fac' P (K.map f) _ (Functor.congr_obj hY c) (Functor.congr_obj hY d)
      (Functor.congr_hom hY f)
  have hex (c : M) : ∃ b : X.obj c ⟶ Y.obj c,
      P.IsHomLift (𝟙 (K.obj c)) b ∧ b ≫ Y.map (ho.from c) = X.map (ho.from c) ≫ a := by
    have hy := h₂ (ho.from c)
    have hx := h₁ (ho.from c)
    exact (Functor.IsStronglyCartesian.universal_property P (K.map (ho.from c)) (Y.map (ho.from c))
      (𝟙 (K.obj c)) (K.map (ho.from c)) (Category.id_comp _).symm (X.map (ho.from c) ≫ a)).exists
  choose b hb he using hex
  have hi (c : M) : IsIso (b c) :=
    Functor.IsStronglyCartesian.isIso_of_base_isIso P (𝟙 (K.obj c)) (b c)
  have hn {c d : M} (f : c ⟶ d) : X.map f ≫ b d = b c ≫ Y.map f := by
    have hy := h₂ (ho.from d)
    have hx := h₁ f
    have := h₂ f
    apply Functor.IsStronglyCartesian.ext P (K.map (ho.from d)) (Y.map (ho.from d)) (K.map f)
    rw [Category.assoc, he, ← Category.assoc, ← X.map_comp, Category.assoc (b c),
      ← Y.map_comp, ho.hom_ext (f ≫ ho.from d) (ho.from c), he]
  refine ⟨NatIso.ofComponents (fun c => asIso (b c)) (fun f => hn f), hb, ?_⟩
  have h := he o
  rw [ho.hom_ext (ho.from o) (𝟙 o), X.map_id, Y.map_id, Category.comp_id, Category.id_comp] at h
  exact h

end HodgeAtoms.Stack
