module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Yoneda

public section

open CategoryTheory

namespace HodgeAtoms.Stack

open MonoidalCategory MonoidalClosed

/-- Currying an isomorphism to the unit, with the unit as parameter, gives an isomorphism. -/
theorem isIso_curry_rightUnitor_comp_of_isIso {C : Type*} [Category C]
    [MonoidalCategory C] [MonoidalClosed C] {A : C} (f : A ⟶ 𝟙_ C) [IsIso f] :
    IsIso (curry ((ρ_ A).hom ≫ f)) := by
  apply isIso_of_yoneda_map_bijective
  intro X
  let e : A ⊗ X ≅ X := whiskerRightIso (asIso f) X ≪≫ λ_ X
  have he (u : X ⟶ 𝟙_ C) :
      uncurry (u ≫ curry ((ρ_ A).hom ≫ f)) = e.hom ≫ u := by
    rw [uncurry_natural_left, uncurry_curry, ← rightUnitor_naturality,
      ← unitors_equal, ← Category.assoc, whisker_exchange, Category.assoc,
      leftUnitor_naturality]
    exact (Category.assoc (f ▷ X) (λ_ X).hom u).symm
  constructor
  · intro u v h
    have h' := congrArg (fun k : X ⟶ (ihom A).obj (𝟙_ C) => uncurry k) h
    exact (cancel_epi e.hom).mp ((he u).symm.trans (h'.trans (he v)))
  · intro v
    refine ⟨e.inv ≫ uncurry v, uncurry_injective ?_⟩
    exact (he _).trans (e.hom_inv_id_assoc _)

end HodgeAtoms.Stack
