module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_normalization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_marked_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_difference

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]
  {A : C}

/-- Attach one marked arm with its equivariant normalization triangle and retain the same restrictions simultaneously at every weight. -/
theorem bigJFixed_equivariant_step [IsTriangulated C] [HasBinaryBiproducts C]
    {A' : C} {n : ℕ} (B : Fin (n+2) → C) (Z : Fin (n+1) → C)
    (x : A ⟶ A) (x' : A' ⟶ A') (d : ∀ i, B i ⟶ B i) (e : ∀ j, Z j ⟶ Z j)
    (r : ∀ i : Fin (n+1), A' ⟶ B i.castSucc) (b : ∀ j, B 0 ⟶ Z j) (c : ∀ j, B j.succ ⟶ Z j)
    (l : A ⟶ A') (p : A ⟶ B (Fin.last (n+1))) {δ : Z (Fin.last n) ⟶ A⟦(1 : ℤ)⟧}
    (v : A' ⟶ Z (Fin.last n))
    (hv : v = r 0 ≫ b (Fin.last n))
    (hs : bigJFixed_cut_squares l p v (c (Fin.last n)) δ x x' (d (Fin.last (n+1))) (e (Fin.last n)))
    (h : Triangle.mk (biprod.lift l p)
      (biprod.fst ≫ v - biprod.snd ≫ c (Fin.last n)) δ ∈ distTriang C)
    (ih : bigJFixed_equivariant_normalization (fun i : Fin (n+1) => B i.castSucc)
      (fun j : Fin n => Z j.castSucc) x' (fun i => d i.castSucc) (fun j => e j.castSucc)
      r (fun j => b j.castSucc) (fun j => c j.castSucc)) :
    ∃ s : ∀ i, A ⟶ B i, (∀ i : Fin (n+1), s i.castSucc = l ≫ r i) ∧
      s (Fin.last (n+1)) = p ∧ bigJFixed_equivariant_normalization B Z x d e s b c := by
  let s : ∀ i, A ⟶ B i := Fin.lastCases (motive := fun i => A ⟶ B i) p (fun j => l ≫ r j)
  have hf (i : Fin (n+1)) : s i.castSucc = l ≫ r i := by simp [s]
  have hg : s (Fin.last (n+1)) = p := by simp [s]
  refine ⟨s,hf,hg,(bigJFixed_equivariant_normalization_iff ..).mpr ?_⟩
  intro σ hσ hσ'
  have hu : bigJFixed_cut_squares l p v (c (Fin.last n)) δ
      (σ A) (σ A') (σ (B (Fin.last (n+1)))) (σ (Z (Fin.last n))) :=
    (bigJFixed_cut_squares_iff ..).mpr ⟨hσ _,hσ _,hσ _,hσ _,by rw [hσ,hσ']⟩
  have hi := (bigJFixed_equivariant_normalization_iff ..).mp ih σ hσ hσ'
  obtain ⟨s',hf',hg',hh⟩ := bigJFixed_weight_marked_step B Z (x - σ A) (x' - σ A')
    (fun i => d i - σ (B i)) (fun j => e j - σ (Z j)) r b c l p v hv
    (bigJFixed_cut_difference hs hu) h hi
  have he : s' = s := by
    funext i
    induction i using Fin.lastCases with
    | last => exact hg'.trans hg.symm
    | cast i => exact (hf' i).trans (hf i).symm
  exact he ▸ hh

end HodgeAtoms.Stack
