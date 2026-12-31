module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- A splitting at the target of a morphism suffices to descend it through an adjunction
when its two comonad pullbacks agree. No splitting at the source is required. -/
@[blueprint "adjunction_split_unit_hom_descent"]
theorem adjunctionSplitUnitHomDescent {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (E K : C) (s : SplitMono (adj.unit.app K)) :
    Function.Injective (fun f : E ⟶ K => L.map f) ∧
      ∀ w : L.obj E ⟶ L.obj K, (∃ f : E ⟶ K, L.map f = w) ↔
        L.map (adj.homEquiv E (L.obj K) w) = w ≫ L.map (adj.unit.app K) := by
  let descend (w : L.obj E ⟶ L.obj K) := adj.homEquiv E (L.obj K) w ≫ s.retraction
  have nat (f : E ⟶ K) : adj.homEquiv E (L.obj K) (L.map f) = f ≫ adj.unit.app K :=
    (adj.unit.naturality f).symm
  have retract (f : E ⟶ K) : descend (L.map f) = f := by
    dsimp only [descend]
    rw [nat, Category.assoc, s.id]
    exact Category.comp_id f
  refine ⟨fun f g h => (retract f).symm.trans ((congrArg descend h).trans (retract g)), ?_⟩
  intro w
  constructor
  · rintro ⟨f, rfl⟩
    rw [nat, L.map_comp]
  · intro hw
    refine ⟨descend w, ?_⟩
    change L.map (adj.homEquiv E (L.obj K) w ≫ s.retraction) = w
    rw [L.map_comp, hw, Category.assoc, ← L.map_comp, s.id]
    exact (congrArg (w ≫ ·) (L.map_id K)).trans (Category.comp_id w)

end HodgeAtoms
