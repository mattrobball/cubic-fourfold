module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- An arrow isomorphism survives functorial transport and a comparison of
the composite functor. It preserves the monicity and zero tests. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_arrow_tests"]
theorem forgettingCartier_arrow_tests {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasZeroMorphisms E] {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (c : F ⋙ G ≅ H)
    {A B : C} {P Q : D} (f : A ⟶ B) (g : P ⟶ Q)
    (h : Nonempty (Arrow.mk (F.map f) ≅ Arrow.mk g)) :
    Nonempty (Arrow.mk (H.map f) ≅ Arrow.mk (G.map g)) ∧
    (Mono (G.map g) → Mono (H.map f)) ∧ (H.map f = 0 ↔ G.map g = 0) := by
  obtain ⟨e⟩ := h
  let r : Arrow.mk (H.map f) ≅ Arrow.mk (G.map g) :=
    Arrow.isoMk' (H.map f) (G.map (F.map f)) (c.symm.app A) (c.symm.app B)
      (c.inv.naturality f).symm ≪≫ G.mapArrow.mapIso e
  have w : r.hom.left ≫ G.map g = H.map f ≫ r.hom.right := Arrow.w r.hom
  refine ⟨⟨r⟩, fun hm => mono_of_mono_fac w.symm, ?_⟩
  constructor
  · intro he
    apply (cancel_epi r.hom.left).mp
    exact w.trans ((congrArg (· ≫ r.hom.right) he).trans
      (by simp))
  · intro he
    apply (cancel_mono r.hom.right).mp
    exact w.symm.trans ((congrArg (r.hom.left ≫ ·) he).trans
      (by simp))

end HodgeAtoms.Stack
