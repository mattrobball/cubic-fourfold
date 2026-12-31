module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_operations

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {V S K : C}

variable {b : V ⟶ S} {j : S ⟶ K}
  {d a : V ⟶ V} {e c : K ⟶ K} {x y : S ⟶ S}

/-- After two corrections the remaining error contains four factors killed on both
sides. The maps inserted between the factors preserve the boundary equations. -/
theorem bigJFixed_boundary_four
    (hn : ∀ f g u v : S ⟶ S,
      (b ≫ f = 0 ∧ f ≫ j = 0) → (b ≫ g = 0 ∧ g ≫ j = 0) →
      (b ≫ u = 0 ∧ u ≫ j = 0) → (b ≫ v = 0 ∧ v ≫ j = 0) → f ≫ g ≫ u ≫ v = 0)
    {f g u v : S ⟶ S} (hf : bigJFixed_boundary_squares b j 0 0 f)
    (hu : ∃ k l, bigJFixed_boundary_squares b j k l u)
    (hv : ∃ k l, bigJFixed_boundary_squares b j k l v)
    (hg : g = f ≫ u ≫ f) : g ≫ v ≫ g = 0 := by
  obtain ⟨k,l,h⟩ := hu
  obtain ⟨k',l',h'⟩ := hv
  have hz := bigJFixed_boundary_squares_zero.mp hf
  have hz₁ := bigJFixed_boundary_squares_zero.mp (show bigJFixed_boundary_squares b j 0 0 (u ≫ f)
    from by simpa only [comp_zero] using h.comp hf)
  have hz₂ := bigJFixed_boundary_squares_zero.mp (show bigJFixed_boundary_squares b j 0 0 (v ≫ f)
    from by simpa only [comp_zero] using h'.comp hf)
  rw [hg]
  simpa only [Category.assoc] using hn f (u ≫ f) (v ≫ f) (u ≫ f) hz hz₁ hz₂ hz₁

end HodgeAtoms.Stack
