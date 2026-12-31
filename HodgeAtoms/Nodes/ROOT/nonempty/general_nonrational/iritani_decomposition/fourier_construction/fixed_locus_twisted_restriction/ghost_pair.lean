module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.Algebra.Homology.DerivedCategory.HomologyZeroNilpotent

public section
open CategoryTheory DerivedCategory Stacks.DerivedTruncation

namespace HodgeAtoms.Stack

/-- On an object of amplitude [-1,0], two endomorphisms invisible
on homology have zero composite. -/
theorem bigJFixed_ghost_pair {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {S : DerivedCategory C} (hs : S.IsGE (-1)) (ht : S.IsLE 0) (f g : S ⟶ S)
    (hf : ∀ i : ℤ, (homologyFunctor C i).map f = 0)
    (hg : ∀ i : ℤ, (homologyFunctor C i).map g = 0) : f ≫ g = 0 := by
  let u : ℕ → (S ⟶ S) := fun n => if n = 0 then f else g
  have hu : ∀ n (i : ℤ), (homologyFunctor C i).map (u n) = 0 := by
    intro n i
    unfold u
    split
    · exact hf i
    · exact hg i
  have h := chainComp_eq_zero (-1) 0 2 (fun _ => S) u (fun _ => hs) (fun _ => ht) hu (by decide)
  change (𝟙 S ≫ f) ≫ g = 0 at h
  rwa [Category.id_comp] at h

end HodgeAtoms.Stack
