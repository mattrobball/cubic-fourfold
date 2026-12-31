module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_squares.api

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]
  {A : C}

/-- The marked binary triangle uses the evaluation at the attaching section
of the prefix. Its surviving-mark formula identifies this with restriction
to the centre followed by evaluation at the new node. -/
theorem bigJFixed_weight_marked_step [IsTriangulated C] [HasBinaryBiproducts C]
    {A' : C} {n : ℕ} (B : Fin (n+2) → C) (Z : Fin (n+1) → C)
    (x : A ⟶ A) (x' : A' ⟶ A') (d : ∀ i, B i ⟶ B i) (e : ∀ j, Z j ⟶ Z j)
    (r : ∀ i : Fin (n+1), A' ⟶ B i.castSucc) (b : ∀ j, B 0 ⟶ Z j) (c : ∀ j, B j.succ ⟶ Z j)
    (l : A ⟶ A') (p : A ⟶ B (Fin.last (n+1))) {δ : Z (Fin.last n) ⟶ A⟦(1 : ℤ)⟧}
    (v : A' ⟶ Z (Fin.last n))
    (hv : v = r 0 ≫ b (Fin.last n))
    (hs : bigJFixed_cut_squares l p v (c (Fin.last n)) δ x x' (d (Fin.last (n+1))) (e (Fin.last n)))
    (h : Triangle.mk (biprod.lift l p)
      (biprod.fst ≫ v - biprod.snd ≫ c (Fin.last n)) δ ∈ distTriang C)
    (ih : bigJFixed_weight_normalization (fun i : Fin (n+1) => B i.castSucc)
      (fun j : Fin n => Z j.castSucc) x' (fun i => d i.castSucc) (fun j => e j.castSucc)
      r (fun j => b j.castSucc) (fun j => c j.castSucc)) :
    ∃ s : ∀ i, A ⟶ B i, (∀ i : Fin (n+1), s i.castSucc = l ≫ r i) ∧
      s (Fin.last (n+1)) = p ∧ bigJFixed_weight_normalization B Z x d e s b c := by
  subst v
  obtain ⟨hl,hp,hb,hc,hw⟩ := (bigJFixed_cut_squares_iff ..).mp hs
  exact bigJFixed_weight_step B Z x x' d e r b c l p h hl hp hb hc hw ih

end HodgeAtoms.Stack
