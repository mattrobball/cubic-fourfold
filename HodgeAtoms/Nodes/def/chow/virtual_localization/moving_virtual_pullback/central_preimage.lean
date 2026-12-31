module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.EqToHom

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- Lift a vertical central endomorphism through a fully faithful functor over a base. -/
theorem central_preimage_over {C D B : Type*} [Category* C] [Category* D] [Category* B]
    (E : C ⥤ D) [E.Full] [E.Faithful] (q : D ⥤ B) (p : C ⥤ B) (h : E ⋙ q = p)
    (x : C) (t : E.obj x ⟶ E.obj x) (ht : q.map t = 𝟙 _)
    (hc : ∀ a : E.obj x ⟶ E.obj x, q.map a = 𝟙 _ → t ≫ a = a ≫ t) :
    ∃ u : x ⟶ x, E.map u = t ∧ p.map u = 𝟙 _ ∧
      ∀ m : x ⟶ x, p.map m = 𝟙 _ → u ≫ m = m ≫ u := by
  subst p
  refine ⟨E.preimage t, E.map_preimage t, ?_, ?_⟩
  · rw [Functor.comp_map, E.map_preimage, ht]
    rfl
  · intro m hm
    apply E.map_injective
    rw [E.map_comp, E.map_comp, E.map_preimage]
    exact hc (E.map m) hm

end HodgeAtoms.Stack
