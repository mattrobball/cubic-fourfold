module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Data.Matrix.Block

public section

open scoped TensorProduct BigOperators Matrix

namespace HodgeAtoms

/-- Pure matrix assembly: if `P, Q` are mutual inverses intertwining `T₀` and `TW`,
`B, C'` have left inverses `L, R` satisfying the restricted-column equations `T₀ * B = B * A₀`,
`TW * C' = C' * A_W`, and the projectors `C' * R` and `B * L` fix `P * B` and `Q * C'`,
then `U = R * P * B` and `V = L * Q * C'` define an `S`-linear equivalence conjugating
`A₀.mulVecLin` to `A_W.mulVecLin`. -/
theorem intertwining_block_conj {S I₀ I₁ I₂ J H₀ H₁ H₂ : Type*} [CommRing S]
    [Fintype I₀] [Fintype I₁] [Fintype I₂] [Fintype J]
    [Fintype H₀] [Fintype H₁] [Fintype H₂]
    [DecidableEq I₀] [DecidableEq I₁] [DecidableEq I₂] [DecidableEq J]
    [DecidableEq H₀] [DecidableEq H₁] [DecidableEq H₂]
    (T₀ : Matrix I₀ I₀ S) (TW : Matrix (I₁ ⊕ Σ _ : J, I₂) (I₁ ⊕ Σ _ : J, I₂) S)
    (A₀ : Matrix H₀ H₀ S) (A_W : Matrix (H₁ ⊕ (H₂ × J)) (H₁ ⊕ (H₂ × J)) S)
    (P : Matrix (I₁ ⊕ Σ _ : J, I₂) I₀ S) (Q : Matrix I₀ (I₁ ⊕ Σ _ : J, I₂) S)
    (B : Matrix I₀ H₀ S) (L : Matrix H₀ I₀ S)
    (C' : Matrix (I₁ ⊕ Σ _ : J, I₂) (H₁ ⊕ (H₂ × J)) S)
    (R : Matrix (H₁ ⊕ (H₂ × J)) (I₁ ⊕ Σ _ : J, I₂) S)
    (hT₀ : T₀ * B = B * A₀) (hTW : TW * C' = C' * A_W)
    (hPT : P * T₀ = TW * P) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hLB : L * B = 1) (hRC : R * C' = 1)
    (hPB : (C' * R) * (P * B) = P * B) (hQC : (B * L) * (Q * C') = Q * C') :
    ∃ e : (H₀ → S) ≃ₗ[S] ((H₁ ⊕ (H₂ × J)) → S),
      e.conj A₀.mulVecLin = A_W.mulVecLin := by
  let U : Matrix (H₁ ⊕ (H₂ × J)) H₀ S := R * P * B
  let V : Matrix H₀ (H₁ ⊕ (H₂ × J)) S := L * Q * C'
  have hCU : C' * U = P * B := by
    calc
      C' * U = (C' * R) * (P * B) := by simp only [U, Matrix.mul_assoc]
      _ = P * B := hPB
  have hBV : B * V = Q * C' := by
    calc
      B * V = (B * L) * (Q * C') := by simp only [V, Matrix.mul_assoc]
      _ = Q * C' := hQC
  have hVU : V * U = 1 := by
    calc
      V * U = L * Q * (C' * U) := by simp only [V, Matrix.mul_assoc]
      _ = L * Q * (P * B) := by rw [hCU]
      _ = L * (Q * P) * B := by simp only [Matrix.mul_assoc]
      _ = L * B := by rw [hQP, Matrix.mul_one]
      _ = 1 := hLB
  have hUV : U * V = 1 := by
    calc
      U * V = R * P * (B * V) := by simp only [U, Matrix.mul_assoc]
      _ = R * P * (Q * C') := by rw [hBV]
      _ = R * (P * Q) * C' := by simp only [Matrix.mul_assoc]
      _ = R * C' := by rw [hPQ, Matrix.mul_one]
      _ = 1 := hRC
  have hUA : U * A₀ = A_W * U := by
    have hCUA : C' * (U * A₀) = C' * (A_W * U) := by
      calc
        C' * (U * A₀) = (C' * U) * A₀ := by rw [← Matrix.mul_assoc]
        _ = P * (B * A₀) := by rw [hCU, Matrix.mul_assoc]
        _ = P * (T₀ * B) := by rw [← hT₀]
        _ = (P * T₀) * B := by rw [← Matrix.mul_assoc]
        _ = (TW * P) * B := by rw [hPT]
        _ = TW * (P * B) := by rw [Matrix.mul_assoc]
        _ = TW * (C' * U) := by rw [← hCU]
        _ = (TW * C') * U := by rw [← Matrix.mul_assoc]
        _ = (C' * A_W) * U := by rw [hTW]
        _ = C' * (A_W * U) := by rw [Matrix.mul_assoc]
    calc
      U * A₀ = (R * C') * (U * A₀) := by rw [hRC, Matrix.one_mul]
      _ = R * (C' * (U * A₀)) := by rw [Matrix.mul_assoc]
      _ = R * (C' * (A_W * U)) := by rw [hCUA]
      _ = (R * C') * (A_W * U) := by rw [← Matrix.mul_assoc]
      _ = A_W * U := by rw [hRC, Matrix.one_mul]
  let e : (H₀ → S) ≃ₗ[S] ((H₁ ⊕ (H₂ × J)) → S) :=
    LinearEquiv.ofLinearMap U.mulVecLin V.mulVecLin
      (by
        ext x i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec])
      (by
        ext x i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec])
  refine ⟨e, ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  change (U *ᵥ (A₀ *ᵥ (V *ᵥ x))) i = (A_W *ᵥ x) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUA, Matrix.mul_assoc A_W U V, hUV,
    Matrix.mul_one]

/-- Converting a translated column identity `E (1 ⊗ₜ v j) = ∑ l, A l j ⊗ₜ v l` for an
ambient endomorphism `E` with matrix `T` in `b.baseChange S` into the matrix equation
`T * B_S = B_S * A`, where `B_S` is the matrix of coordinates of `v` in `b` mapped into `S`. -/
theorem column_eq_to_matrix_mul {K S V I H : Type*} [CommRing K] [CommRing S] [Algebra K S]
    [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    (b : Module.Basis I K V) (v : H → V)
    (T : Matrix I I S) (A : Matrix H H S)
    (hcol : ∀ j : H,
      Matrix.toLin (b.baseChange S) (b.baseChange S) T ((1 : S) ⊗ₜ[K] v j) =
        ∑ l : H, A l j ⊗ₜ[K] v l) :
    let B_S : Matrix I H S := Matrix.of fun a j => algebraMap K S (b.repr (v j) a)
    T * B_S = B_S * A := by
  intro B_S
  ext i j
  have hv_base : ∀ (w : V) (s : S),
      ((b.baseChange S).repr (s ⊗ₜ[K] w)) i = s * algebraMap K S (b.repr w i) := by
    intro w s
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_comm]
  have h1_expand : (1 : S) ⊗ₜ[K] v j = ∑ a : I, B_S a j • (b.baseChange S a) := by
    conv_lhs => rw [← b.sum_repr (v j)]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [TensorProduct.tmul_smul, Module.Basis.baseChange_apply, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul, mul_one, mul_one]
    rfl
  have hcoord := congrArg (fun y => (b.baseChange S).coord i y) (hcol j)
  rw [h1_expand, map_sum, map_sum, map_sum] at hcoord
  have hLHS : ∑ a : I, (b.baseChange S).coord i
        (Matrix.toLin (b.baseChange S) (b.baseChange S) T (B_S a j • b.baseChange S a)) =
      (T * B_S) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, Matrix.toLin_self, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one, mul_comm]
    · intro k _ hki
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hki.symm, smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hRHS : ∑ l : H, (b.baseChange S).coord i (A l j ⊗ₜ[K] v l) = (B_S * A) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Module.Basis.coord_apply, hv_base (v l) (A l j), mul_comm]
    rfl
  rw [← hLHS, ← hRHS]
  exact hcoord

/-- Block-diagonal assembly of the target column equations `T₁ * B₁ = B₁ * A₁` and
`T₂ k * B₂ = B₂ * A₂ k` into `TW * C'_S = C'_S * fromBlocks A₁ 0 0 (blockDiagonal A₂)`. -/
theorem block_column_eq_to_matrix_mul {K S V₁ V₂ I₁ I₂ J H₁ H₂ : Type*}
    [CommRing K] [CommRing S] [Algebra K S]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J] [DecidableEq J]
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    (b₁ : Module.Basis I₁ K V₁) (b₂ : Module.Basis I₂ K V₂)
    (v₁ : H₁ → V₁) (v₂ : H₂ → V₂)
    (TW : Matrix (I₁ ⊕ Σ _ : J, I₂) (I₁ ⊕ Σ _ : J, I₂) S)
    (T₁ : Matrix I₁ I₁ S) (T₂ : J → Matrix I₂ I₂ S)
    (hTW₁₁ : ∀ i₁ j₁, TW (Sum.inl i₁) (Sum.inl j₁) = T₁ i₁ j₁)
    (hTW₁₂ : ∀ i₁ j₂, TW (Sum.inl i₁) (Sum.inr j₂) = 0)
    (hTW₂₁ : ∀ i₂ j₁, TW (Sum.inr i₂) (Sum.inl j₁) = 0)
    (hTW₂₂ : ∀ k k' i₂ j₂, TW (Sum.inr ⟨k', i₂⟩) (Sum.inr ⟨k, j₂⟩) =
      if k' = k then T₂ k i₂ j₂ else 0)
    (A₁ : Matrix H₁ H₁ S) (A₂ : J → Matrix H₂ H₂ S)
    (hcol₁ :
      let B₁ : Matrix I₁ H₁ S := Matrix.of fun a j => algebraMap K S (b₁.repr (v₁ j) a)
      T₁ * B₁ = B₁ * A₁)
    (hcol₂ : ∀ k : J,
      let B₂ : Matrix I₂ H₂ S := Matrix.of fun a j => algebraMap K S (b₂.repr (v₂ j) a)
      T₂ k * B₂ = B₂ * A₂ k) :
    let bW := b₁.prod (Pi.basis fun _ : J => b₂)
    let vW : (H₁ ⊕ (H₂ × J)) → V₁ × (J → V₂) :=
      Sum.elim (fun i => (v₁ i, 0)) (fun ij => (0, Pi.single ij.2 (v₂ ij.1)))
    let C'_S : Matrix (I₁ ⊕ Σ _ : J, I₂) (H₁ ⊕ (H₂ × J)) S :=
      Matrix.of fun a k => algebraMap K S (bW.repr (vW k) a)
    TW * C'_S = C'_S * Matrix.fromBlocks A₁ 0 0 (Matrix.blockDiagonal A₂) := by
  intro bW vW C'_S
  have hC₁₁ : ∀ i₁ j₁, C'_S (Sum.inl i₁) (Sum.inl j₁) = algebraMap K S (b₁.repr (v₁ j₁) i₁) := by
    intro i₁ j₁
    simp [C'_S, bW, vW, Module.Basis.prod_repr_inl]
  have hC₁₂ : ∀ i₁ j₂, C'_S (Sum.inl i₁) (Sum.inr j₂) = 0 := by
    intro i₁ j₂
    simp [C'_S, bW, vW, Module.Basis.prod_repr_inl]
  have hC₂₁ : ∀ i₂ j₁, C'_S (Sum.inr i₂) (Sum.inl j₁) = 0 := by
    intro i₂ j₁
    simp [C'_S, bW, vW, Module.Basis.prod_repr_inr]
  have hC₂₂ : ∀ (k : J) (i₂ : I₂) (j₂ : H₂) (l : J),
      C'_S (Sum.inr ⟨k, i₂⟩) (Sum.inr (j₂, l)) =
        if k = l then algebraMap K S (b₂.repr (v₂ j₂) i₂) else 0 := by
    intro k i₂ j₂ l
    change algebraMap K S (bW.repr (0, Pi.single l (v₂ j₂)) (Sum.inr ⟨k, i₂⟩)) = _
    rw [Module.Basis.prod_repr_inr, Pi.basis_repr]
    by_cases hkl : k = l
    · subst hkl
      simp [Pi.single_eq_same]
    · simp [hkl]
  ext row col
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  cases row with
  | inl i₁ =>
    cases col with
    | inl j₁ =>
      have hL2 : ∑ x : Σ _ : J, I₂, TW (Sum.inl i₁) (Sum.inr x) * C'_S (Sum.inr x) (Sum.inl j₁) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hTW₁₂, zero_mul]
      have hR2 : ∑ x : H₂ × J, C'_S (Sum.inl i₁) (Sum.inr x) *
          (Matrix.fromBlocks A₁ 0 0 (Matrix.blockDiagonal A₂)) (Sum.inr x) (Sum.inl j₁) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hC₁₂, zero_mul]
      rw [hL2, hR2, add_zero, add_zero]
      have h1 := congrFun (congrFun hcol₁ i₁) j₁
      rw [Matrix.mul_apply, Matrix.mul_apply] at h1
      simpa [hTW₁₁, hC₁₁, Matrix.fromBlocks_apply₁₁] using h1
    | inr jl =>
      obtain ⟨j₂, l⟩ := jl
      have hL1 : ∑ x : I₁, TW (Sum.inl i₁) (Sum.inl x) * C'_S (Sum.inl x) (Sum.inr (j₂, l)) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hC₁₂, mul_zero]
      have hL2 : ∑ x : Σ _ : J, I₂, TW (Sum.inl i₁) (Sum.inr x) * C'_S (Sum.inr x) (Sum.inr (j₂, l)) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hTW₁₂, zero_mul]
      have hR1 : ∑ x : H₁, C'_S (Sum.inl i₁) (Sum.inl x) *
          (Matrix.fromBlocks A₁ 0 0 (Matrix.blockDiagonal A₂)) (Sum.inl x) (Sum.inr (j₂, l)) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Matrix.fromBlocks_apply₁₂]
      have hR2 : ∑ x : H₂ × J, C'_S (Sum.inl i₁) (Sum.inr x) *
          (Matrix.fromBlocks A₁ 0 0 (Matrix.blockDiagonal A₂)) (Sum.inr x) (Sum.inr (j₂, l)) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hC₁₂, zero_mul]
      rw [hL1, hL2, hR1, hR2]
  | inr ki₂ =>
    obtain ⟨k', i₂⟩ := ki₂
    cases col with
    | inl j₁ =>
      have hL1 : ∑ x : I₁, TW (Sum.inr ⟨k', i₂⟩) (Sum.inl x) * C'_S (Sum.inl x) (Sum.inl j₁) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hTW₂₁, zero_mul]
      have hL2 : ∑ x : Σ _ : J, I₂, TW (Sum.inr ⟨k', i₂⟩) (Sum.inr x) * C'_S (Sum.inr x) (Sum.inl j₁) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hC₂₁, mul_zero]
      have hR1 : ∑ x : H₁, C'_S (Sum.inr ⟨k', i₂⟩) (Sum.inl x) *
          (Matrix.fromBlocks A₁ 0 0 (Matrix.blockDiagonal A₂)) (Sum.inl x) (Sum.inl j₁) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hC₂₁, zero_mul]
      have hR2 : ∑ x : H₂ × J, C'_S (Sum.inr ⟨k', i₂⟩) (Sum.inr x) *
          (Matrix.fromBlocks A₁ 0 0 (Matrix.blockDiagonal A₂)) (Sum.inr x) (Sum.inl j₁) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Matrix.fromBlocks_apply₂₁]
      rw [hL1, hL2, hR1, hR2]
    | inr jl =>
      obtain ⟨j₂, l⟩ := jl
      have hL1 : ∑ x : I₁, TW (Sum.inr ⟨k', i₂⟩) (Sum.inl x) * C'_S (Sum.inl x) (Sum.inr (j₂, l)) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hTW₂₁, zero_mul]
      have hR1 : ∑ x : H₁, C'_S (Sum.inr ⟨k', i₂⟩) (Sum.inl x) *
          (Matrix.fromBlocks A₁ 0 0 (Matrix.blockDiagonal A₂)) (Sum.inl x) (Sum.inr (j₂, l)) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hC₂₁, zero_mul]
      rw [hL1, hR1, zero_add, zero_add, Fintype.sum_sigma, Fintype.sum_prod_type_right]
      have hL_simp :
          ∑ k : J, ∑ a : I₂, TW (Sum.inr ⟨k', i₂⟩) (Sum.inr ⟨k, a⟩) *
            C'_S (Sum.inr ⟨k, a⟩) (Sum.inr (j₂, l)) =
          if k' = l then ∑ a : I₂, T₂ l i₂ a * algebraMap K S (b₂.repr (v₂ j₂) a) else 0 := by
        rw [Finset.sum_eq_single l]
        · by_cases hkl : k' = l
          · subst hkl
            rw [ite_eq_left rfl]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hTW₂₂, hC₂₂, ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right hkl]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [hTW₂₂, ite_eq_right hkl, zero_mul]
        · intro k _ hkl
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [hC₂₂, ite_eq_right hkl, mul_zero]
        · intro hl
          exact absurd (Finset.mem_univ l) hl
      have hR_simp :
          ∑ k : J, ∑ a : H₂, C'_S (Sum.inr ⟨k', i₂⟩) (Sum.inr (a, k)) *
            (Matrix.fromBlocks A₁ 0 0 (Matrix.blockDiagonal A₂)) (Sum.inr (a, k)) (Sum.inr (j₂, l)) =
          if k' = l then ∑ a : H₂, algebraMap K S (b₂.repr (v₂ a) i₂) * A₂ l a j₂ else 0 := by
        rw [Finset.sum_eq_single l]
        · by_cases hkl : k' = l
          · subst hkl
            rw [ite_eq_left rfl]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hC₂₂, ite_eq_left rfl, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply_eq]
          · rw [ite_eq_right hkl]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [hC₂₂, ite_eq_right hkl, zero_mul]
        · intro k _ hkl
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply_ne _ _ _ hkl, mul_zero]
        · intro hl
          exact absurd (Finset.mem_univ l) hl
      rw [hL_simp, hR_simp]
      by_cases hkl : k' = l
      · rw [ite_eq_left hkl, ite_eq_left hkl]
        have h2 := congrFun (congrFun (hcol₂ l) i₂) j₂
        rw [Matrix.mul_apply, Matrix.mul_apply] at h2
        exact h2
      · rw [ite_eq_right hkl, ite_eq_right hkl]

end HodgeAtoms
