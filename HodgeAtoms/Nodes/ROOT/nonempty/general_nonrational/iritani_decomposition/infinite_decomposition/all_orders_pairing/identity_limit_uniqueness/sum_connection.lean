module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.laurent_z_poly
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.TensorProduct.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.horizontal_summands
public import Mathlib.LinearAlgebra.Basis.Prod

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The operator `z D + v ⋆` satisfies the Leibniz rule on multiples of basis vectors when the
product with `v` is linear over the coefficients in the other factor. -/
theorem connection_operator_leibniz {R A V ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup V] [Module R V] (φ : Module.Basis ι R V) (z : A) (D : A →ₗ[R] A) (hD : D 1 = 0)
    (star : (A ⊗[R] V) →+ (A ⊗[R] V) →+ (A ⊗[R] V)) (v : A ⊗[R] V)
    (hlin : ∀ (a : A) (y : A ⊗[R] V), star v (a • y) = a • star v y)
    (T : (A ⊗[R] V) → (A ⊗[R] V))
    (hT : ∀ (a : A) (x : V), T (a ⊗ₜ[R] x) = (z * D a) ⊗ₜ[R] x + star v (a ⊗ₜ[R] x))
    (a : A) (q : ι) :
    T (a • Algebra.TensorProduct.basis A φ q) =
      (z * D a) • Algebra.TensorProduct.basis A φ q +
        a • T (Algebra.TensorProduct.basis A φ q) := by
  have h : ∀ (c : A), c • ((1 : A) ⊗ₜ[R] φ q) = c ⊗ₜ[R] φ q := fun c => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [Algebra.TensorProduct.basis_apply, h, h, hT, hT, hD, mul_zero, TensorProduct.zero_tmul,
    zero_add, ← hlin, h]

/-- The Leibniz rule for an operator on `M × (K → N)` acting on each summand separately. -/
theorem connection_sum_leibniz {A M N K ι κ : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Fintype K] [DecidableEq K]
    (β : Module.Basis ι A M) (γ : Module.Basis κ A N) (d : A → A) (TM : M →+ M) (TN : K → N →+ N)
    (hTM : ∀ (a : A) (q : ι), TM (a • β q) = d a • β q + a • TM (β q))
    (hTN : ∀ (j : K) (a : A) (q : κ), TN j (a • γ q) = d a • γ q + a • TN j (γ q)) :
    ∃ T : (M × (K → N)) →+ (M × (K → N)), (∀ x, T x = (TM x.1, fun j => TN j (x.2 j))) ∧
      ∀ (a : A) (q : ι ⊕ (Σ _ : K, κ)), T (a • (β.prod (Pi.basis fun _ : K => γ)) q) =
        d a • (β.prod (Pi.basis fun _ : K => γ)) q +
          a • T ((β.prod (Pi.basis fun _ : K => γ)) q) := by
  refine ⟨{ toFun := fun x => (TM x.1, fun j => TN j (x.2 j))
            map_zero' := Prod.ext (map_zero TM) (funext fun j => map_zero (TN j))
            map_add' := fun x y => Prod.ext (map_add TM _ _) (funext fun j => map_add (TN j) _ _) },
    fun _ => rfl, ?_⟩
  rintro a (q | ⟨j, q⟩)
  · refine Prod.ext ?_ (funext fun i => ?_)
    · simpa [Module.Basis.prod_apply] using hTM a q
    · simp [Module.Basis.prod_apply]
  · refine Prod.ext ?_ (funext fun i => ?_)
    · simp [Module.Basis.prod_apply]
    · by_cases hij : i = j
      · subst hij
        simpa [Module.Basis.prod_apply, Pi.basis_apply] using hTN i a q
      · simp [Module.Basis.prod_apply, Pi.basis_apply, Pi.single_eq_of_ne hij]

/-- A block diagonal matrix with nilpotent blocks is nilpotent. -/
theorem fromBlocks_blockDiagonal_isNilpotent {S ι κ K : Type*} [CommRing S] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype K] [DecidableEq K] (B : Matrix ι ι S)
    (C : K → Matrix κ κ S) (hB : IsNilpotent B) (hC : ∀ j, IsNilpotent (C j)) :
    IsNilpotent (Matrix.fromBlocks B 0 0 (Matrix.blockDiagonal' C)) := by
  obtain ⟨n, hn⟩ := hB
  choose m hm using hC
  refine ⟨n + ∑ j, m j, ?_⟩
  have h : C ^ (n + ∑ j, m j) = 0 := funext fun j => pow_eq_zero_of_le
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Nat.le_add_left _ _)) (hm j)
  rw [Matrix.fromBlocks_diagonal_pow, ← Matrix.blockDiagonal'_pow, h,
    pow_eq_zero_of_le (Nat.le_add_right _ _) hn, Matrix.blockDiagonal'_zero, Matrix.fromBlocks_zero]

/-- Suppose each block of a block diagonal matrix over a graded Laurent completion is a scalar,
which acts as a multiple of a fixed shift of the powers of `a`, plus a matrix without negative
powers of `a` and with nilpotent constant part. Then the whole matrix is a diagonal matrix of such
scalars plus a matrix with the same two properties, whose constant part respects the scalars. -/
theorem blockMatrix_scalar_split {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) {ι κ K : Type} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype K] [DecidableEq K] :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (B : Matrix ι ι laur.1) (C : K → Matrix κ κ laur.1) (cB : laur.1) (cC : K → laur.1) (m : ℕ)
      (_ : (∀ (s t : ι) (j : ℕ) (k : ℤ), k < 0 →
          LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k
            ((B - cB • (1 : Matrix ι ι laur.1)) s t) = 0) ∧
        IsNilpotent (Matrix.of fun s t : ι => laurentZPoly hdegA laur (0 : ℤ)
          ((B - cB • (1 : Matrix ι ι laur.1)) s t)) ∧
        ∃ δ : ℂ, ∀ (x : laur.1) (j : ℕ) (k : ℤ),
          LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k (cB * x) =
            δ * LaurentCompletionPresentation.coefficient laur.2.2.2.2 j (k + m) x)
      (_ : ∀ i, (∀ (s t : κ) (j : ℕ) (k : ℤ), k < 0 →
          LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k
            ((C i - cC i • (1 : Matrix κ κ laur.1)) s t) = 0) ∧
        IsNilpotent (Matrix.of fun s t : κ => laurentZPoly hdegA laur (0 : ℤ)
          ((C i - cC i • (1 : Matrix κ κ laur.1)) s t)) ∧
        ∃ δ : ℂ, ∀ (x : laur.1) (j : ℕ) (k : ℤ),
          LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k (cC i * x) =
            δ * LaurentCompletionPresentation.coefficient laur.2.2.2.2 j (k + m) x),
      ∃ (Δ : ι ⊕ (Σ _ : K, κ) → laur.1) (δ : ι ⊕ (Σ _ : K, κ) → ℂ),
        (∀ (p : ι ⊕ (Σ _ : K, κ)) (x : laur.1) (j : ℕ) (k : ℤ),
          LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k (Δ p * x) =
            δ p * LaurentCompletionPresentation.coefficient laur.2.2.2.2 j (k + m) x) ∧
        (let N := Matrix.fromBlocks B 0 0 (Matrix.blockDiagonal' C) - Matrix.diagonal Δ;
          (∀ (p q : ι ⊕ (Σ _ : K, κ)) (j : ℕ) (k : ℤ), k < 0 →
            LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k (N p q) = 0) ∧
          (∀ (p q : ι ⊕ (Σ _ : K, κ)) (j : ℕ), δ p ≠ δ q →
            LaurentCompletionPresentation.coefficient laur.2.2.2.2 j 0 (N p q) = 0) ∧
          IsNilpotent (Matrix.of fun p q : ι ⊕ (Σ _ : K, κ) =>
            laurentZPoly hdegA laur (0 : ℤ) (N p q))) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro B C cB cC m ⟨hB, hBn, δB, hδB⟩ hC
  choose hC hCn δC hδC using hC
  refine ⟨Sum.elim (fun _ => cB) fun x : (Σ _ : K, κ) => cC x.1, Sum.elim (fun _ => δB) fun x : (Σ _ : K, κ) => δC x.1, ?_, ?_⟩
  · rintro (p | ⟨i, p⟩) x j k
    · exact hδB x j k
    · exact hδC i x j k
  have hll : ∀ p q : ι, (Matrix.fromBlocks B 0 0 (Matrix.blockDiagonal' C) -
      Matrix.diagonal (Sum.elim (fun _ => cB) fun x : (Σ _ : K, κ) => cC x.1) :
        Matrix (ι ⊕ (Σ _ : K, κ)) (ι ⊕ (Σ _ : K, κ)) laur.1) (Sum.inl p) (Sum.inl q) =
        (B - cB • (1 : Matrix ι ι laur.1)) p q := by
    intro p q
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hlr : ∀ (p : ι) (q : Σ _ : K, κ), (Matrix.fromBlocks B 0 0 (Matrix.blockDiagonal' C) -
      Matrix.diagonal (Sum.elim (fun _ => cB) fun x : (Σ _ : K, κ) => cC x.1) :
        Matrix (ι ⊕ (Σ _ : K, κ)) (ι ⊕ (Σ _ : K, κ)) laur.1) (Sum.inl p) (Sum.inr q) = 0 := by
    intro p q
    simp [Matrix.diagonal_apply]
  have hrl : ∀ (p : Σ _ : K, κ) (q : ι), (Matrix.fromBlocks B 0 0 (Matrix.blockDiagonal' C) -
      Matrix.diagonal (Sum.elim (fun _ => cB) fun x : (Σ _ : K, κ) => cC x.1) :
        Matrix (ι ⊕ (Σ _ : K, κ)) (ι ⊕ (Σ _ : K, κ)) laur.1) (Sum.inr p) (Sum.inl q) = 0 := by
    intro p q
    simp [Matrix.diagonal_apply]
  have hrr : ∀ p q : (Σ _ : K, κ), (Matrix.fromBlocks B 0 0 (Matrix.blockDiagonal' C) -
      Matrix.diagonal (Sum.elim (fun _ => cB) fun x : (Σ _ : K, κ) => cC x.1) :
        Matrix (ι ⊕ (Σ _ : K, κ)) (ι ⊕ (Σ _ : K, κ)) laur.1) (Sum.inr p) (Sum.inr q) =
        Matrix.blockDiagonal' (fun i => C i - cC i • (1 : Matrix κ κ laur.1)) p q := by
    rintro ⟨i, p⟩ ⟨j, q⟩
    by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal'_apply_eq]
      simp [Matrix.diagonal_apply, Matrix.one_apply, Matrix.blockDiagonal'_apply_eq]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
      have h1 : Matrix.blockDiagonal' C ⟨i, p⟩ ⟨j, q⟩ = 0 :=
        Matrix.blockDiagonal'_apply_ne C p q hij
      simp [Matrix.diagonal_apply, h1, hij]
  have hP0 : laurentZPoly hdegA laur (0 : ℤ) 0 = 0 :=
    (laurentZPoly_eq_zero_iff hdegA laur 0 0).mpr fun a => map_zero _
  intro N
  refine ⟨?_, ?_, ?_⟩
  · rintro (p | ⟨i, p⟩) (q | ⟨i', q⟩) j k hk
    · exact (congrArg _ (hll p q)).trans (hB p q j k hk)
    · exact (congrArg _ (hlr p ⟨i', q⟩)).trans (map_zero _)
    · exact (congrArg _ (hrl ⟨i, p⟩ q)).trans (map_zero _)
    · refine (congrArg _ (hrr ⟨i, p⟩ ⟨i', q⟩)).trans ?_
      by_cases hij : i = i'
      · subst hij
        rw [Matrix.blockDiagonal'_apply_eq]
        exact hC i p q j k hk
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, map_zero]
  · rintro (p | ⟨i, p⟩) (q | ⟨i', q⟩) j hne
    · exact absurd rfl hne
    · exact (congrArg _ (hlr p ⟨i', q⟩)).trans (map_zero _)
    · exact (congrArg _ (hrl ⟨i, p⟩ q)).trans (map_zero _)
    · refine (congrArg _ (hrr ⟨i, p⟩ ⟨i', q⟩)).trans ?_
      have hij : i ≠ i' := fun h => hne (congrArg δC h)
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, map_zero]
  · have hN : (Matrix.of fun p q : ι ⊕ (Σ _ : K, κ) => laurentZPoly hdegA laur (0 : ℤ) (N p q)) =
        Matrix.fromBlocks (Matrix.of fun s t : ι => laurentZPoly hdegA laur (0 : ℤ)
          ((B - cB • (1 : Matrix ι ι laur.1)) s t)) 0 0
          (Matrix.blockDiagonal' fun i => Matrix.of fun s t : κ => laurentZPoly hdegA laur (0 : ℤ)
            ((C i - cC i • (1 : Matrix κ κ laur.1)) s t)) := by
      ext1 p q
      rcases p with p | ⟨i, p⟩ <;> rcases q with q | ⟨i', q⟩
      · exact congrArg _ (hll p q)
      · exact (congrArg _ (hlr p ⟨i', q⟩)).trans hP0
      · exact (congrArg _ (hrl ⟨i, p⟩ q)).trans hP0
      · refine (congrArg (laurentZPoly hdegA laur (0 : ℤ)) (hrr ⟨i, p⟩ ⟨i', q⟩)).trans ?_
        rw [Matrix.fromBlocks_apply₂₂]
        by_cases hij : i = i'
        · subst hij
          rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
          rfl
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, Matrix.blockDiagonal'_apply_ne _ _ _ hij]
          exact hP0
    rw [hN]
    exact fromBlocks_blockDiagonal_isNilpotent _ _ hBn hCn

end HodgeAtoms
