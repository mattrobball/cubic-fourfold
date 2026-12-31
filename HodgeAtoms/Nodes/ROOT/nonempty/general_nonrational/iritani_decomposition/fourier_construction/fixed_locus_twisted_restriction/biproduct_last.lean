module
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- Separate the last entry in an ordered sum, keeping all projections. -/
theorem bigJFixed_biproduct_last {D : Type*} [Category* D] [Preadditive D]
    [HasFiniteBiproducts D] [HasBinaryBiproducts D] {n : ℕ} (F : Fin (n+1) → D) :
    let G := fun i : Fin n => F i.castSucc
    ∃ e : (⨁ G) ⊞ F (Fin.last n) ≅ ⨁ F,
      (∀ j : Fin n, e.hom ≫ biproduct.π F j.castSucc = biprod.fst ≫ biproduct.π G j) ∧
      e.hom ≫ biproduct.π F (Fin.last n) = biprod.snd := by
  intro G
  let p : ∀ j, (⨁ G) ⊞ F (Fin.last n) ⟶ F j :=
    Fin.lastCases (motive := fun j => (⨁ G) ⊞ F (Fin.last n) ⟶ F j)
      biprod.snd (fun j => biprod.fst ≫ biproduct.π G j)
  let q : ⨁ F ⟶ (⨁ G) ⊞ F (Fin.last n) :=
    biprod.lift (biproduct.lift (f := G) (fun j => biproduct.π F j.castSucc))
      (biproduct.π F (Fin.last n))
  have h : ∀ j : Fin n, biproduct.lift p ≫ biproduct.π F j.castSucc =
      biprod.fst ≫ biproduct.π G j := by intro j; simp [p]
  have k : biproduct.lift p ≫ biproduct.π F (Fin.last n) = biprod.snd := by simp [p]
  refine ⟨⟨biproduct.lift p,q,?_,?_⟩,h,k⟩
  · apply biprod.hom_ext
    · apply biproduct.hom_ext
      intro j
      simp [q,h]
    · simp [q,k]
  · apply biproduct.hom_ext
    intro i
    induction i using Fin.lastCases with
    | last => rw [Category.assoc,k]; simp [q]
    | cast j => rw [Category.assoc,h]; simp [q]

end HodgeAtoms.Stack
