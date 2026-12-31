module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_squares.api
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {A B D Z : C}

/-- Pass from the action at a point to its difference with the chosen scalar.
The shift on the boundary is the shift of the difference. -/
theorem bigJFixed_cut_difference {l : A ⟶ B} {r : A ⟶ D} {b : B ⟶ Z} {c : D ⟶ Z}
    {δ : Z ⟶ A⟦(1 : ℤ)⟧} {x x' : A ⟶ A} {d d' : B ⟶ B} {e e' : D ⟶ D} {z z' : Z ⟶ Z}
    (h : bigJFixed_cut_squares l r b c δ x d e z)
    (h' : bigJFixed_cut_squares l r b c δ x' d' e' z') :
    bigJFixed_cut_squares l r b c δ (x - x') (d - d') (e - e') (z - z') := by
  obtain ⟨hl,hr,hb,hc,hw⟩ := (bigJFixed_cut_squares_iff ..).mp h
  obtain ⟨hl',hr',hb',hc',hw'⟩ := (bigJFixed_cut_squares_iff ..).mp h'
  refine (bigJFixed_cut_squares_iff ..).mpr ⟨?_,?_,?_,?_,?_⟩
  · rw [Preadditive.sub_comp, Preadditive.comp_sub, hl, hl']
  · rw [Preadditive.sub_comp, Preadditive.comp_sub, hr, hr']
  · rw [Preadditive.sub_comp, Preadditive.comp_sub, hb, hb']
  · rw [Preadditive.sub_comp, Preadditive.comp_sub, hc, hc']
  · rw [Preadditive.sub_comp, hw, hw', Functor.map_sub, Preadditive.comp_sub]

end HodgeAtoms.Stack
