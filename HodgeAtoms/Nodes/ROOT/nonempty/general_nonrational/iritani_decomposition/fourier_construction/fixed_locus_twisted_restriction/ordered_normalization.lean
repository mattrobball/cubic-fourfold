module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.biproduct_last

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Add the last arm to an ordered normalization triangle. The restrictions
on the prefix factor through the partial normalization, and the new row
is exactly the difference of the two evaluations at the last node. -/
theorem bigJFixed_ordered_normalization
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    [HasFiniteBiproducts D] [HasBinaryBiproducts D]
    {n : ℕ} (F : Fin (n+2) → D) (N : Fin (n+1) → D)
    (x : ∀ j, F 0 ⟶ N j) (y : ∀ j, F j.succ ⟶ N j)
    {A B : D} (a : A ⟶ B) (b : A ⟶ F (Fin.last (n+1)))
    (r : ∀ i : Fin (n+1), B ⟶ F i.castSucc) :
    let G := fun i : Fin (n+1) => F i.castSucc
    let M := fun j : Fin n => N j.castSucc
    ∀ {u : N (Fin.last n) ⟶ A⟦(1 : ℤ)⟧} {v : (⨁ M) ⟶ B⟦(1 : ℤ)⟧},
    Triangle.mk (biprod.lift a b)
      (biprod.fst ≫ r 0 ≫ x (Fin.last n) - biprod.snd ≫ y (Fin.last n)) u ∈ distTriang D →
    Triangle.mk (biproduct.lift (f := G) r) (biproduct.lift (f := M) fun j =>
      biproduct.π G 0 ≫ x j.castSucc - biproduct.π G j.succ ≫ y j.castSucc) v ∈ distTriang D →
    ∃ (s : ∀ i, A ⟶ F i) (δ : (⨁ N) ⟶ A⟦(1 : ℤ)⟧),
      (∀ i : Fin (n+1), s i.castSucc = a ≫ r i) ∧ s (Fin.last (n+1)) = b ∧
      Triangle.mk (biproduct.lift s) (biproduct.lift fun j =>
        biproduct.π F 0 ≫ x j - biproduct.π F j.succ ≫ y j) δ ∈ distTriang D := by
  intro G M u v h k
  obtain ⟨e,he,hl⟩ := bigJFixed_biproduct_last F
  obtain ⟨f,hf,hm⟩ := bigJFixed_biproduct_last N
  let z : (⨁ G) ⊞ F (Fin.last (n+1)) ⟶ N (Fin.last n) :=
    biprod.fst ≫ biproduct.π G 0 ≫ x (Fin.last n) - biprod.snd ≫ y (Fin.last n)
  obtain ⟨w,hw⟩ := bigJFixed_arm_normalization h k z (by
    simp [z, Preadditive.comp_sub]
    apply congrArg (fun d : B ⟶ N (Fin.last n) => (biprod.fst : B ⊞ F (Fin.last (n+1)) ⟶ B) ≫ d)
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun d : B ⟶ G 0 => d ≫ x (Fin.last n))
      (biproduct.lift_π (f := G) r 0)))
  let t := biprod.lift a b ≫ biprod.map (biproduct.lift (f := G) r) (𝟙 _) ≫ e.hom
  refine ⟨fun i => t ≫ biproduct.π F i, f.inv ≫ w, ?_, ?_, ?_⟩
  · intro i
    simp [t,he,G]
  · simp [t,hl,G]
  refine isomorphic_distinguished _ hw _ (Triangle.isoMk _ _ (Iso.refl _) e.symm f.symm ?_ ?_ ?_)
  · rw [← cancel_mono e.hom]
    apply biproduct.hom_ext
    intro i
    simp [t]
  · rw [← cancel_epi e.hom, ← cancel_mono f.hom]
    apply biproduct.hom_ext
    intro i
    have h0 : e.hom ≫ biproduct.π F 0 = biprod.fst ≫ biproduct.π G 0 := he 0
    induction i using Fin.lastCases with
    | last =>
      simp [hm, z, G, M, Preadditive.comp_sub, reassoc_of% h0, reassoc_of% hl]
      exact Category.assoc _ _ _
    | cast j =>
      have hj := he j.succ
      change e.hom ≫ biproduct.π F j.castSucc.succ = _ at hj
      simp [hf, G, M, Preadditive.comp_sub, reassoc_of% h0, reassoc_of% hj]
      exact Category.assoc _ _ _
  · simp

end HodgeAtoms.Stack
