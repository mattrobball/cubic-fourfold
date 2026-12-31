module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Complex step for `exists_koszulCochain_last`: maps between the terms of two chain complexes
whose squares anticommute with the differentials extend to a map from the negative extension of
the first complex to the shift of the negative extension of the second. -/
theorem exists_extend_shift_map
    {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Limits.HasZeroObject C]
    (K L : ChainComplex C ℕ)
    (a : ∀ k : ℕ, K.X (k + 1) ⟶ L.X k)
    (ha : ∀ k : ℕ, K.d (k + 2) (k + 1) ≫ a k =
      - (a (k + 1) ≫ L.d (k + 1) k)) :
    ∃ δ : K.extend ComplexShape.embeddingDownNat ⟶
        (L.extend ComplexShape.embeddingDownNat)⟦(1 : ℤ)⟧,
      ∀ k : ℕ,
        (K.extendXIso ComplexShape.embeddingDownNat
          (i' := -((k + 1 : ℕ) : ℤ)) (i := k + 1) (by simp)).inv ≫
        δ.f (-((k + 1 : ℕ) : ℤ)) ≫
        (CochainComplex.shiftFunctorObjXIso (L.extend ComplexShape.embeddingDownNat) 1
          (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).hom ≫
        (L.extendXIso ComplexShape.embeddingDownNat
          (i' := -(k : ℤ)) (i := k) (by simp)).hom = a k := by
  classical
  let e := ComplexShape.embeddingDownNat
  let f : ∀ i, (K.extend e).X i ⟶ ((L.extend e)⟦(1 : ℤ)⟧).X i := fun i =>
    match i with
    | Int.ofNat _ => 0
    | Int.negSucc k =>
        (K.extendXIso e (i' := Int.negSucc k) (i := k + 1) (by dsimp [e]; omega)).hom ≫
          a k ≫
        (L.extendXIso e (i' := Int.negSucc k + 1) (i := k) (by dsimp [e]; omega)).inv
  have hf_neg (k : ℕ) : f (Int.negSucc k) =
      (K.extendXIso e (i' := Int.negSucc k) (i := k + 1) (by dsimp [e]; omega)).hom ≫
        a k ≫
      (L.extendXIso e (i' := Int.negSucc k + 1) (i := k) (by dsimp [e]; omega)).inv := rfl
  have hf_nonneg (q : ℕ) : f (Int.ofNat q) = 0 := rfl
  have hsucc (k : ℕ) : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
  have htop (k : ℕ) : Int.negSucc k + 1 = -(k : ℤ) := by omega
  have hzero : (L.extend e).d 0 1 = 0 := by
    apply HomologicalComplex.extend_d_from_eq_zero (K := L) (e := e) (i' := 0) (j' := 1)
      (i := 0) (by simp [e])
    rw [ComplexShape.down_Rel]
    omega
  let δ : K.extend e ⟶ (L.extend e)⟦(1 : ℤ)⟧ :=
    { f := f
      comm' := by
        intro i j hij
        rw [ComplexShape.up_Rel] at hij
        subst j
        cases i with
        | ofNat q =>
            rw [hf_nonneg q]
            rw [show (Int.ofNat q : ℤ) + 1 = Int.ofNat (q + 1) by simp, hf_nonneg (q + 1)]
            simp
        | negSucc k =>
            cases k with
            | zero =>
                have hi : (Int.negSucc 0 : ℤ) + 1 = Int.ofNat 0 := by decide
                rw [hi, hf_nonneg 0]
                rw [hf_neg 0]
                have hBd : ((L.extend e)⟦(1 : ℤ)⟧).d (Int.negSucc 0) (Int.ofNat 0) = 0 := by
                  rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one]
                  have hd : (L.extend e).d ((Int.negSucc 0 : ℤ) + 1)
                      ((Int.ofNat 0 : ℤ) + 1) = 0 := by
                    simpa using hzero
                  rw [hd]
                  simp
                rw [hBd]
                simp
            | succ k =>
                have hi : Int.negSucc (k + 1) + 1 = Int.negSucc k := hsucc k
                rw [hi, hf_neg (k + 1), hf_neg k]
                have hKd : (K.extend e).d (Int.negSucc (k + 1)) (Int.negSucc k) =
                    (K.extendXIso e (i' := Int.negSucc (k + 1)) (i := k + 2)
                      (by dsimp [e]; omega)).hom ≫
                    K.d (k + 2) (k + 1) ≫
                    (K.extendXIso e (i' := Int.negSucc k) (i := k + 1)
                      (by dsimp [e]; omega)).inv := by
                  exact HomologicalComplex.extend_d_eq (K := K) (e := e)
                    (i' := Int.negSucc (k + 1)) (j' := Int.negSucc k)
                    (i := k + 2) (j := k + 1)
                    (by dsimp [e]; omega) (by dsimp [e]; omega)
                have hLd : ((L.extend e)⟦(1 : ℤ)⟧).d (Int.negSucc (k + 1)) (Int.negSucc k) =
                    - ((L.extendXIso e (i' := Int.negSucc k) (i := k + 1)
                        (by dsimp [e]; omega)).hom ≫
                      L.d (k + 1) k ≫
                      (L.extendXIso e (i' := Int.negSucc k + 1) (i := k)
                        (by dsimp [e]; omega)).inv) := by
                  rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one]
                  change -1 • (L.extend e).d (Int.negSucc k) (Int.negSucc k + 1) =
                    - ((L.extendXIso e (i' := Int.negSucc k) (i := k + 1)
                        (by dsimp [e] <;> omega)).hom ≫
                      L.d (k + 1) k ≫
                      (L.extendXIso e (i' := Int.negSucc k + 1) (i := k)
                        (by dsimp [e] <;> omega)).inv)
                  have hd : (L.extend e).d (Int.negSucc k) (Int.negSucc k + 1) =
                      (L.extendXIso e (i' := Int.negSucc k) (i := k + 1)
                        (by dsimp [e] <;> omega)).hom ≫
                      L.d (k + 1) k ≫
                      (L.extendXIso e (i' := Int.negSucc k + 1) (i := k)
                        (by dsimp [e] <;> omega)).inv :=
                    HomologicalComplex.extend_d_eq (K := L) (e := e)
                      (i' := Int.negSucc k) (j' := Int.negSucc k + 1) (i := k + 1) (j := k)
                      (by dsimp [e] <;> omega) (by dsimp [e] <;> omega)
                  rw [hd]
                  simp
                rw [hKd, hLd]
                simp only [Category.assoc, CategoryTheory.Preadditive.comp_neg,
                  Iso.inv_hom_id_assoc]
                calc
                  - ((K.extendXIso e (i' := Int.negSucc (k + 1)) (i := k + 2)
                        (by dsimp [e] <;> omega)).hom ≫
                      a (k + 1) ≫ L.d (k + 1) k ≫
                      (L.extendXIso e (i' := Int.negSucc k + 1) (i := k)
                        (by dsimp [e] <;> omega)).inv) =
                    (K.extendXIso e (i' := Int.negSucc (k + 1)) (i := k + 2)
                        (by dsimp [e] <;> omega)).hom ≫
                      (-(a (k + 1) ≫ L.d (k + 1) k)) ≫
                      (L.extendXIso e (i' := Int.negSucc k + 1) (i := k)
                        (by dsimp [e] <;> omega)).inv := by
                    simp [Category.assoc, CategoryTheory.Preadditive.comp_neg,
                      CategoryTheory.Preadditive.neg_comp]
                  _ = (K.extendXIso e (i' := Int.negSucc (k + 1)) (i := k + 2)
                        (by dsimp [e] <;> omega)).hom ≫
                      (K.d (k + 2) (k + 1) ≫ a k) ≫
                      (L.extendXIso e (i' := Int.negSucc k + 1) (i := k)
                        (by dsimp [e] <;> omega)).inv := by
                    rw [← ha k]
                  _ = (K.extendXIso e (i' := Int.negSucc (k + 1)) (i := k + 2)
                        (by dsimp [e] <;> omega)).hom ≫
                      K.d (k + 2) (k + 1) ≫ a k ≫
                      (L.extendXIso e (i' := Int.negSucc k + 1) (i := k)
                        (by dsimp [e] <;> omega)).inv := by
                    simp [Category.assoc]
    }
  refine ⟨δ, ?_⟩
  intro k
  have hf : δ.f (Int.negSucc k) =
      (K.extendXIso e (i' := Int.negSucc k) (i := k + 1) (by dsimp [e]; omega)).hom ≫
        a k ≫
      (L.extendXIso e (i' := Int.negSucc k + 1) (i := k) (by dsimp [e]; omega)).inv := rfl
  change (K.extendXIso ComplexShape.embeddingDownNat
      (i' := Int.negSucc k) (i := k + 1) (by rfl)).inv ≫
    δ.f (Int.negSucc k) ≫
    (CochainComplex.shiftFunctorObjXIso (L.extend ComplexShape.embeddingDownNat) 1
      (Int.negSucc k) (-(k : ℤ)) (by omega)).hom ≫
    (L.extendXIso ComplexShape.embeddingDownNat
      (i' := -(k : ℤ)) (i := k) (by rfl)).hom = a k
  rw [hf]
  dsimp only [e]
  simp only [Category.assoc]
  have hExtIso : ∀ {i : ℕ} {i' m : ℤ} (h : i' = m)
      (h1 : e.f i = i') (h2 : e.f i = m),
      L.extendXIso e h1 =
        (L.extend e).XIsoOfEq h ≪≫ L.extendXIso e h2 := by
    intro i i' m h h1 h2
    subst m
    simp [HomologicalComplex.XIsoOfEq_rfl]
  have hcancel : (L.extendXIso ComplexShape.embeddingDownNat
        (i' := Int.negSucc k + 1) (i := k)
        (by rw [ComplexShape.embeddingDownNat_f]; omega)).inv ≫
      (CochainComplex.shiftFunctorObjXIso (L.extend ComplexShape.embeddingDownNat) 1
        (Int.negSucc k) (-(k : ℤ)) (by omega)).hom ≫
      (L.extendXIso ComplexShape.embeddingDownNat
        (i' := -(k : ℤ)) (i := k)
        (by rw [ComplexShape.embeddingDownNat_f])).hom = 𝟙 (L.X k) := by
    have h := hExtIso (i := k) (i' := Int.negSucc k + 1) (m := -(k : ℤ))
      (by omega)
      (by rw [ComplexShape.embeddingDownNat_f]; omega)
      (by rw [ComplexShape.embeddingDownNat_f])
    rw [h]
    dsimp only [e]
    simp [Iso.inv_hom_id_assoc]
  rw [hcancel]
  simp only [Iso.inv_hom_id_assoc, Category.comp_id]

end HodgeAtoms
