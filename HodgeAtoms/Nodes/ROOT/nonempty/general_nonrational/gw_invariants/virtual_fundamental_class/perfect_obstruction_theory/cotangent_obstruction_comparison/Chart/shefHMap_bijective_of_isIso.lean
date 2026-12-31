module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf

/-- The map on cohomology induced by an isomorphism of abelian sheaves is bijective. -/
theorem shefHMap_bijective_of_isIso
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] [HasExt.{x} (Sheaf J AddCommGrpCat.{v})]
    {F G : Sheaf J AddCommGrpCat.{v}} (e : F ≅ G) (n : ℕ) :
    Function.Bijective (Sheaf.H.map e.hom n) := by
  have key : ∀ {F G : Sheaf J AddCommGrpCat.{v}} (e : F ≅ G) (x : Sheaf.H F n),
      Sheaf.H.map e.inv n (Sheaf.H.map e.hom n x) = x := by
    intro F G e x
    rw [← Sheaf.H.map_comp_apply]
    rw [e.hom_inv_id]
    exact Sheaf.H.map_id_apply x
  refine ⟨fun x y hxy => ?_, fun y => ⟨Sheaf.H.map e.inv n y, ?_⟩⟩
  · have := congrArg (Sheaf.H.map e.inv n) hxy
    rwa [key e x, key e y] at this
  · exact key e.symm y

end HodgeAtoms.Stack
