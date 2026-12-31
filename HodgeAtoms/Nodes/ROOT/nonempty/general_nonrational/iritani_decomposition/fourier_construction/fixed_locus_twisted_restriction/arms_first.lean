module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.biproduct_last

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Put the arm sections first and the central sections last. Reversing
the evaluation difference negates the boundary of the node triangle. -/
theorem bigJFixed_arms_first {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [HasFiniteBiproducts D] [HasBinaryBiproducts D]
    {n : ℕ} {U K : D} (F : Fin (n+1) → D) (N : Fin n → D)
    (r : ∀ i, U ⟶ F i) (b : ∀ j, F 0 ⟶ N j) (c : ∀ j, F j.succ ⟶ N j)
    (t : K ≅ ⨁ N) {δ : (⨁ N) ⟶ U⟦(1 : ℤ)⟧}
    (h : Triangle.mk (biproduct.lift r) (biproduct.lift fun j =>
      biproduct.π F 0 ≫ b j - biproduct.π F j.succ ≫ c j) δ ∈ distTriang D) :
    let G := fun i : Fin n => F i.succ
    Triangle.mk (biprod.lift (biproduct.lift (f := G) (fun j => r j.succ)) (r 0))
      (biprod.desc ((biproduct.lift (f := N) fun j => biproduct.π G j ≫ c j) ≫ t.inv)
        (-(biproduct.lift b ≫ t.inv))) (-(t.hom ≫ δ)) ∈ distTriang D := by
  intro G
  have split : ∃ e : (⨁ G) ⊞ F 0 ≅ ⨁ F,
      (∀ j : Fin n, e.hom ≫ biproduct.π F j.succ = biprod.fst ≫ biproduct.π G j) ∧
      e.hom ≫ biproduct.π F 0 = biprod.snd := by
    let p : ∀ j, (⨁ G) ⊞ F 0 ⟶ F j :=
      Fin.cases (motive := fun j => (⨁ G) ⊞ F 0 ⟶ F j)
        biprod.snd (fun j => biprod.fst ≫ biproduct.π G j)
    let q : ⨁ F ⟶ (⨁ G) ⊞ F 0 :=
      biprod.lift (biproduct.lift (f := G) (fun j => biproduct.π F j.succ))
        (biproduct.π F 0)
    have h : ∀ j : Fin n, biproduct.lift p ≫ biproduct.π F j.succ =
        biprod.fst ≫ biproduct.π G j := by intro j; simp [p]
    have k : biproduct.lift p ≫ biproduct.π F 0 = biprod.snd := by simp [p]
    refine ⟨⟨biproduct.lift p,q,?_,?_⟩,h,k⟩
    · apply biprod.hom_ext
      · apply biproduct.hom_ext
        intro j
        simp [q,h]
      · simp [q,k]
    · apply biproduct.hom_ext
      intro i
      induction i using Fin.cases with
      | zero => rw [Category.assoc,k]; simp [q]
      | succ j => rw [Category.assoc,h]; simp [q]

  obtain ⟨e,he,h0⟩ := split
  let neg : K ≅ ⨁ N := ⟨-t.hom, -t.inv, by simp, by simp⟩
  refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ (Iso.refl _) e neg ?_ ?_ ?_)
  · apply biproduct.hom_ext
    intro i
    induction i using Fin.cases with
    | zero => simp [h0]
    | succ j => simp [he]
  · apply biprod.hom_ext' <;> apply biproduct.hom_ext <;> intro j
    all_goals simp [neg, Preadditive.comp_sub, reassoc_of% h0, reassoc_of% (he j)]
  · simp [neg]

end HodgeAtoms.Stack
