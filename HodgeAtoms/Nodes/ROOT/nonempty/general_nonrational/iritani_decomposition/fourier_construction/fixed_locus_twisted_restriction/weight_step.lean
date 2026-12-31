module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_normalization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_binary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_normalization

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]
  {A : C}

/-- Extend a normalization by its last arm. Restrict the binary triangle before
pasting the triangles on the selected summands. This needs no equivariance assumption
on the boundary supplied by the octahedral axiom. -/
theorem bigJFixed_weight_step [IsTriangulated C] [HasBinaryBiproducts C]
    {A' : C} {n : ℕ} (B : Fin (n+2) → C) (Z : Fin (n+1) → C)
    (x : A ⟶ A) (x' : A' ⟶ A') (d : ∀ i, B i ⟶ B i) (e : ∀ j, Z j ⟶ Z j)
    (r : ∀ i : Fin (n+1), A' ⟶ B i.castSucc) (b : ∀ j, B 0 ⟶ Z j) (c : ∀ j, B j.succ ⟶ Z j)
    (l : A ⟶ A') (p : A ⟶ B (Fin.last (n+1))) {δ : Z (Fin.last n) ⟶ A⟦(1 : ℤ)⟧}
    (h : Triangle.mk (biprod.lift l p)
      (biprod.fst ≫ r 0 ≫ b (Fin.last n) - biprod.snd ≫ c (Fin.last n)) δ ∈ distTriang C)
    (hl : x ≫ l = l ≫ x') (hp : x ≫ p = p ≫ d (Fin.last (n+1)))
    (hb : x' ≫ r 0 ≫ b (Fin.last n) = (r 0 ≫ b (Fin.last n)) ≫ e (Fin.last n))
    (hc : d (Fin.last (n+1)) ≫ c (Fin.last n) = c (Fin.last n) ≫ e (Fin.last n))
    (hw : e (Fin.last n) ≫ δ = δ ≫ x⟦(1 : ℤ)⟧')
    (ih : bigJFixed_weight_normalization (fun i : Fin (n+1) => B i.castSucc)
      (fun j : Fin n => Z j.castSucc) x' (fun i => d i.castSucc) (fun j => e j.castSucc)
      r (fun j => b j.castSucc) (fun j => c j.castSucc)) :
    ∃ s : ∀ i, A ⟶ B i, (∀ i : Fin (n+1), s i.castSucc = l ≫ r i) ∧
      s (Fin.last (n+1)) = p ∧ bigJFixed_weight_normalization B Z x d e s b c := by
  obtain ⟨hr,hpre⟩ := (bigJFixed_weight_normalization_iff ..).mp ih
  let s : ∀ i, A ⟶ B i := Fin.lastCases (motive := fun i => A ⟶ B i) p (fun j => l ≫ r j)
  have hs (i : Fin (n+1)) : s i.castSucc = l ≫ r i := by simp [s]
  have ht : s (Fin.last (n+1)) = p := by simp [s]
  refine ⟨s,hs,ht,(bigJFixed_weight_normalization_iff ..).mpr ⟨?_,?_⟩⟩
  · intro i
    induction i using Fin.lastCases with
    | last => rw [ht]; exact hp
    | cast i => rw [hs, ← Category.assoc, hl, Category.assoc, hr, Category.assoc]
  intro F N P Q hP hQ
  obtain ⟨W,M,a,v,hM,ha,hv⟩ := hpre (fun i => F i.castSucc) (fun j => N j.castSucc)
    (fun i => P i.castSucc) (fun j => Q j.castSucc)
    (fun i => hP i.castSucc) (fun j => hQ j.castSucc)
  obtain ⟨V,L,w,hL,hi,hj,hu⟩ := bigJFixed_weight_binary n h x x' _ _ hl hp hb hc hw
    M (P (Fin.last (n+1))) (Q (Fin.last n)) hM (hP _) (hQ _)
  erw [Category.assoc (r 0), reassoc_of% (ha 0)] at hu
  obtain ⟨t,ε,hf,hg,he⟩ := bigJFixed_ordered_normalization F N
    (fun j => (P 0).i ≫ b j ≫ (Q j).r) (fun j => (P j.succ).i ≫ c j ≫ (Q j).r)
    (L.i ≫ l ≫ M.r) (L.i ≫ p ≫ (P (Fin.last (n+1))).r) a hu hv
  refine ⟨V,L,t,ε,hL,?_,he⟩
  intro i
  induction i using Fin.lastCases with
  | last => rw [ht,hg]; exact hj
  | cast i =>
    rw [hs,hf,← Category.assoc,hi,Category.assoc,ha]
    simp only [Category.assoc]

end HodgeAtoms.Stack
