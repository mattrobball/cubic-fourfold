module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_degree_piece_public.gradedTensorDegreePiece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry.api
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.lof_tmul_mem_gradedTensorDegreePiece

public section

open scoped TensorProduct DirectSum

set_option linter.unusedSectionVars false

namespace HodgeAtoms

/-- Every element of `H ⊗ A` is a sum of basis elements tensor coordinates. -/
theorem exists_sum_basis_tmul {K H A : Type} [Fintype K] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup A] [Module ℂ A] (b : Module.Basis K ℂ H) (y : H ⊗[ℂ] A) :
    ∃ s : K → A, y = ∑ k, b k ⊗ₜ[ℂ] s k := by
  classical
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    exact ⟨s + t, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  | tmul h a =>
    refine ⟨fun k => b.repr h k • a, ?_⟩
    conv_lhs => rw [← b.sum_repr h, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun k _ => TensorProduct.smul_tmul _ _ _

/-- The coordinates of an element of `H ⊗ A` in a basis of `H` are determined. -/
theorem sum_basis_tmul_injective {K H A : Type} [Fintype K] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup A] [Module ℂ A] (b : Module.Basis K ℂ H) {s t : K → A}
    (h : ∑ k, b k ⊗ₜ[ℂ] s k = ∑ k, b k ⊗ₜ[ℂ] t k) : s = t := by
  classical
  have key (u : K → A) (i : K) :
      TensorProduct.lid ℂ A ((b.coord i).rTensor A (∑ k, b k ⊗ₜ[ℂ] u k)) = u i := by
    simp [map_sum, Finsupp.single_apply, ite_smul]
  funext i
  rw [← key s i, h, key t i]

/-- The coordinates in one basis of an element written with other vectors. -/
theorem coordinates_of_sum_tmul {K L H A : Type} [Fintype K] [Fintype L]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup A] [Module ℂ A]
    (b : Module.Basis L ℂ H) (v : K → H) (w : K → A) (u : L → A)
    (h : ∑ l, b l ⊗ₜ[ℂ] u l = ∑ k, v k ⊗ₜ[ℂ] w k) (l : L) :
    u l = ∑ k, b.repr (v k) l • w k := by
  classical
  refine congrFun (sum_basis_tmul_injective b (s := u)
    (t := fun l => ∑ k, b.repr (v k) l • w k) ?_) l
  rw [h]
  simp_rw [TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [← b.sum_repr (v k), TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun l _ => TensorProduct.smul_tmul _ _ _

section

variable {A HT HX HC IX J : Type} {ιZ : ℕ → Type} [Ring A] [Algebra ℂ A]
  [AddCommGroup HT] [Module ℂ HT] [AddCommGroup HX] [Module ℂ HX] [AddCommGroup HC] [Module ℂ HC]
  [Fintype IX] [Fintype (Σ q, ιZ q)] [Fintype J] [Fintype (IX ⊕ (Σ q, J × ιZ q))]
  (bT : Module.Basis (IX ⊕ (Σ q, J × ιZ q)) ℂ HT) (bX : Module.Basis IX ℂ HX)
  (bZ : Module.Basis (Σ q, ιZ q) ℂ HC)
  (E E' : (IX ⊕ (Σ q, J × ιZ q)) → (IX ⊕ (Σ q, J × ιZ q)) → A)

/-- Two mutually inverse matrices over a ring `A`, acting on coordinates standing to the left of
the entries, give an isomorphism from `HT ⊗ A` to the product of `HX ⊗ A` and copies of
`HC ⊗ A`. -/
theorem exists_blockMatrix_equiv
    (hr : ∀ x : (IX ⊕ (Σ q, J × ιZ q)) → A,
      (fun i => ∑ k, (∑ j, x j * E k j) * E' i k) = x)
    (hl : ∀ x : (IX ⊕ (Σ q, J × ιZ q)) → A,
      (fun i => ∑ k, (∑ j, x j * E' k j) * E i k) = x) :
    ∃ Psi : HT ⊗[ℂ] A ≃ₗ[ℂ] (HX ⊗[ℂ] A) × (J → HC ⊗[ℂ] A),
      ∀ s : (IX ⊕ (Σ q, J × ιZ q)) → A, Psi (∑ k, bT k ⊗ₜ[ℂ] s k) =
        (∑ i, bX i ⊗ₜ[ℂ] ∑ k, s k * E (.inl i) k,
          fun j => ∑ i, bZ i ⊗ₜ[ℂ] ∑ k, s k * E (.inr ⟨i.1, (j, i.2)⟩) k) := by
  classical
  let coord {K H : Type} [Fintype K] [AddCommGroup H] [Module ℂ H] (b : Module.Basis K ℂ H) :
      (K → A) →ₗ[ℂ] H ⊗[ℂ] A :=
    ∑ k, (TensorProduct.mk ℂ H A (b k)).comp (LinearMap.proj k)
  have hcoord {K H : Type} [Fintype K] [AddCommGroup H] [Module ℂ H] (b : Module.Basis K ℂ H)
      (s : K → A) : coord b s = ∑ k, b k ⊗ₜ[ℂ] s k := by
    simp [coord, LinearMap.sum_apply]
  have hbij {K H : Type} [Fintype K] [AddCommGroup H] [Module ℂ H] (b : Module.Basis K ℂ H) :
      Function.Bijective (coord b) := by
    constructor
    · intro s t h
      rw [hcoord, hcoord] at h
      exact sum_basis_tmul_injective b h
    · intro y
      obtain ⟨s, rfl⟩ := exists_sum_basis_tmul b y
      exact ⟨s, hcoord b s⟩
  let eq {K H : Type} [Fintype K] [AddCommGroup H] [Module ℂ H] (b : Module.Basis K ℂ H) :
      (K → A) ≃ₗ[ℂ] H ⊗[ℂ] A := LinearEquiv.ofBijective (coord b) (hbij b)
  let act (M : (IX ⊕ (Σ q, J × ιZ q)) → (IX ⊕ (Σ q, J × ιZ q)) → A) :
      ((IX ⊕ (Σ q, J × ιZ q)) → A) →ₗ[ℂ] ((IX ⊕ (Σ q, J × ιZ q)) → A) :=
    { toFun := fun x i => ∑ j, x j * M i j
      map_add' := fun x y => by funext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by funext i; simp [Finset.smul_sum] }
  let mid : ((IX ⊕ (Σ q, J × ιZ q)) → A) ≃ₗ[ℂ] ((IX ⊕ (Σ q, J × ιZ q)) → A) :=
    LinearEquiv.ofLinearMap (act E) (act E')
      (LinearMap.ext fun x => hl x) (LinearMap.ext fun x => hr x)
  let split : ((IX ⊕ (Σ q, J × ιZ q)) → A) ≃ₗ[ℂ] (IX → A) × (J → (Σ q, ιZ q) → A) :=
    { toFun := fun x => (fun i => x (.inl i), fun j i => x (.inr ⟨i.1, (j, i.2)⟩))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => Sum.elim y.1 fun i => y.2 i.2.1 ⟨i.1, i.2.2⟩
      left_inv := fun x => by funext i; rcases i with i | ⟨q, j, i⟩ <;> rfl
      right_inv := fun _ => rfl }
  refine ⟨(eq bT).symm.trans (mid.trans (split.trans
    (LinearEquiv.prodCongr (eq bX) (LinearEquiv.piCongrRight fun _ => eq bZ)))), fun s => ?_⟩
  have h1 : (eq bT).symm (∑ k, bT k ⊗ₜ[ℂ] s k) = s := by
    rw [LinearEquiv.symm_apply_eq]
    exact (hcoord bT s).symm
  rw [LinearEquiv.trans_apply, h1]
  exact Prod.ext (hcoord bX _) (funext fun j => hcoord bZ _)

variable {bT bX bZ E}
  {Psi : HT ⊗[ℂ] A ≃ₗ[ℂ] (HX ⊗[ℂ] A) × (J → HC ⊗[ℂ] A)}
  (hPsi : ∀ s : (IX ⊕ (Σ q, J × ιZ q)) → A, Psi (∑ k, bT k ⊗ₜ[ℂ] s k) =
        (∑ i, bX i ⊗ₜ[ℂ] ∑ k, s k * E (.inl i) k,
          fun j => ∑ i, bZ i ⊗ₜ[ℂ] ∑ k, s k * E (.inr ⟨i.1, (j, i.2)⟩) k))

include hPsi

/-- The isomorphism of a block matrix commutes with left multiplication of the coefficients. -/
theorem blockMatrix_equiv_lTensor (f : A) (y : HT ⊗[ℂ] A) :
    Psi (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
      (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Psi y).1,
        fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Psi y).2 j)) := by
  obtain ⟨s, rfl⟩ := exists_sum_basis_tmul bT y
  have h : LinearMap.lTensor HT (LinearMap.mulLeft ℂ f) (∑ k, bT k ⊗ₜ[ℂ] s k) =
      ∑ k, bT k ⊗ₜ[ℂ] (f * s k) := by
    simp [map_sum]
  rw [h, hPsi, hPsi]
  simp [map_sum, mul_assoc]

/-- The isomorphism of a block matrix on a basis vector. -/
theorem blockMatrix_equiv_basis (a : IX ⊕ (Σ q, J × ιZ q)) :
    Psi (bT a ⊗ₜ[ℂ] 1) =
      (∑ i, bX i ⊗ₜ[ℂ] E (.inl i) a, fun j => ∑ i, bZ i ⊗ₜ[ℂ] E (.inr ⟨i.1, (j, i.2)⟩) a) := by
  classical
  have h : bT a ⊗ₜ[ℂ] (1 : A) = ∑ k, bT k ⊗ₜ[ℂ] (Pi.single a (1 : A) : _ → A) k := by
    rw [Finset.sum_eq_single a (fun k _ hk => by rw [Pi.single_eq_of_ne hk, TensorProduct.tmul_zero])
      (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
  have h2 (i) : ∑ k, (Pi.single a (1 : A) : _ → A) k * E i k = E i a := by
    rw [Finset.sum_eq_single a (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul])
      (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, one_mul]
  rw [h, hPsi]
  simp only [h2]

/-- Intertwining in coordinates gives the operator identities of the isomorphism. -/
theorem blockMatrix_equiv_intertwining {Dir Ξ : Type}
    {nablaTb : Dir → HT ⊗[ℂ] A → HT ⊗[ℂ] A}
    {nablaTd : Ξ → HT ⊗[ℂ] A → HT ⊗[ℂ] A} {nablaTz : HT ⊗[ℂ] A → HT ⊗[ℂ] A}
    {nablaXb : Dir → HX ⊗[ℂ] A → HX ⊗[ℂ] A}
    {nablaXd : Ξ → HX ⊗[ℂ] A → HX ⊗[ℂ] A} {nablaXz : HX ⊗[ℂ] A → HX ⊗[ℂ] A}
    {nablaCb : J → Dir → HC ⊗[ℂ] A → HC ⊗[ℂ] A}
    {nablaCd : J → Ξ → HC ⊗[ℂ] A → HC ⊗[ℂ] A}
    {nablaCz : J → HC ⊗[ℂ] A → HC ⊗[ℂ] A}
    (h : finiteSlicePullbackIntertwining bT bX bZ (fun i k => E (.inl i) k)
      (fun j i k => E (.inr ⟨i.1, (j, i.2)⟩) k)
      nablaTb nablaTd nablaTz nablaXb nablaXd nablaXz nablaCb nablaCd nablaCz) :
    (∀ α f, Psi (nablaTb α f) = (nablaXb α (Psi f).1, fun j => nablaCb j α ((Psi f).2 j))) ∧
    (∀ ξ f, Psi (nablaTd ξ f) = (nablaXd ξ (Psi f).1, fun j => nablaCd j ξ ((Psi f).2 j))) ∧
    (∀ f, Psi (nablaTz f) = (nablaXz (Psi f).1, fun j => nablaCz j ((Psi f).2 j))) := by
  have h' := (finiteSlicePullbackIntertwining_iff ..).mp h
  refine ⟨fun α f => ?_, fun ξ f => ?_, fun f => ?_⟩
  · obtain ⟨s, rfl⟩ := exists_sum_basis_tmul bT f
    obtain ⟨t, ht⟩ := exists_sum_basis_tmul bT (nablaTb α (∑ k, bT k ⊗ₜ[ℂ] s k))
    obtain ⟨h1, h2⟩ := (h' s t).1 α ht
    rw [ht, hPsi, hPsi]
    exact Prod.ext h1.symm (funext fun j => (h2 j).symm)
  · obtain ⟨s, rfl⟩ := exists_sum_basis_tmul bT f
    obtain ⟨t, ht⟩ := exists_sum_basis_tmul bT (nablaTd ξ (∑ k, bT k ⊗ₜ[ℂ] s k))
    obtain ⟨h1, h2⟩ := (h' s t).2.1 ξ ht
    rw [ht, hPsi, hPsi]
    exact Prod.ext h1.symm (funext fun j => (h2 j).symm)
  · obtain ⟨s, rfl⟩ := exists_sum_basis_tmul bT f
    obtain ⟨t, ht⟩ := exists_sum_basis_tmul bT (nablaTz (∑ k, bT k ⊗ₜ[ℂ] s k))
    obtain ⟨h1, h2⟩ := (h' s t).2.2 ht
    rw [ht, hPsi, hPsi]
    exact Prod.ext h1.symm (funext fun j => (h2 j).symm)

/-- Isometry in coordinates gives the pairing identity of the isomorphism. -/
theorem blockMatrix_equiv_isometry
    {pairT : HT ⊗[ℂ] A →ₗ[ℂ] HT ⊗[ℂ] A →ₗ[ℂ] A}
    {pairX : HX ⊗[ℂ] A →ₗ[ℂ] HX ⊗[ℂ] A →ₗ[ℂ] A}
    {pairC : HC ⊗[ℂ] A →ₗ[ℂ] HC ⊗[ℂ] A →ₗ[ℂ] A}
    (h : finiteSlicePullbackIsometry bT bX bZ (fun i k => E (.inl i) k)
      (fun (j : J) i k => E (.inr ⟨i.1, (j, i.2)⟩) k) pairT pairX pairC) (u v : HT ⊗[ℂ] A) :
    pairT u v = pairX (Psi u).1 (Psi v).1 + ∑ j, pairC ((Psi u).2 j) ((Psi v).2 j) := by
  obtain ⟨s, rfl⟩ := exists_sum_basis_tmul bT u
  obtain ⟨t, rfl⟩ := exists_sum_basis_tmul bT v
  rw [hPsi, hPsi]
  exact (finiteSlicePullbackIsometry_iff ..).mp h s t

end

/-- In a homogeneous basis, an element of total degree `w` has coordinates of degree `w` minus
the degree of the basis vector. -/
theorem exists_homogeneous_coordinates {V : ℕ → Type} [∀ n, AddCommGroup (V n)]
    [∀ n, Module ℂ (V n)] {A K : Type} [AddCommGroup A] [Module ℂ A] [Fintype K]
    (piece : ℤ → Submodule ℂ A) (b : Module.Basis K ℂ (⨁ n, V n)) (δ : K → ℕ)
    (hδ : ∀ k n, n ≠ δ k → (b k) n = 0) (w : ℤ) (y : (⨁ n, V n) ⊗[ℂ] A)
    (hy : y ∈ gradedTensorDegreePiece (V := V) piece w) :
    ∃ s : K → A, (∀ k, s k ∈ piece (w - δ k)) ∧ y = ∑ k, b k ⊗ₜ[ℂ] s k := by
  classical
  -- a homogeneous vector only uses basis vectors of its degree
  have hrepr (n : ℕ) (v : V n) (k : K) (hk : δ k ≠ n) :
      b.repr (DirectSum.lof ℂ ℕ V n v) k = 0 := by
    let c := b.repr (DirectSum.lof ℂ ℕ V n v)
    let x : ⨁ n, V n := ∑ l, (if δ l = n then c l else 0) • b l
    have hx : x = DirectSum.lof ℂ ℕ V n v := by
      refine DFinsupp.ext fun m => ?_
      have hsum : DirectSum.lof ℂ ℕ V n v = ∑ l, c l • b l := (b.sum_repr _).symm
      have hev (f : K → ℂ) : (∑ l, f l • b l) m = ∑ l, f l • (b l) m := by
        have hc (x : ⨁ n, V n) : x m = DirectSum.component ℂ ℕ V m x := rfl
        simp only [hc, map_sum, map_smul]
      by_cases hm : m = n
      · subst hm
        rw [hsum, hev, hev]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : δ l = m
        · rw [ite_eq_left hl]
        · rw [ite_eq_right hl, hδ l m (Ne.symm hl), smul_zero, smul_zero]
      · rw [hev]
        refine (Finset.sum_eq_zero fun l _ => ?_).trans
          (DFinsupp.single_eq_of_ne hm).symm
        by_cases hl : δ l = n
        · rw [hδ l m (fun h => hm (h.trans hl)), smul_zero]
        · rw [ite_eq_right hl, zero_smul]
    have h2 : b.repr x k = if δ k = n then c k else 0 := by
      simp only [x]
      rw [b.repr_sum_self]
    rw [← hx, h2, ite_eq_right hk]
  let S : Submodule ℂ ((⨁ n, V n) ⊗[ℂ] A) :=
    { carrier := {y | ∃ s : K → A, (∀ k, s k ∈ piece (w - δ k)) ∧ y = ∑ k, b k ⊗ₜ[ℂ] s k}
      zero_mem' := ⟨0, fun k => (piece _).zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
        exact ⟨s + t, fun k => (piece _).add_mem (hs k) (ht k), by
          simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro c _ ⟨s, hs, rfl⟩
        exact ⟨c • s, fun k => (piece _).smul_mem c (hs k), by
          simp [Finset.smul_sum]⟩ }
  refine EquivariantLoop.gradedTensorDegreePiece_le piece w S ?_ hy
  intro n v q hq
  refine ⟨fun k => b.repr (DirectSum.lof ℂ ℕ V n v) k • q, fun k => ?_, ?_⟩
  · by_cases hk : δ k = n
    · rw [hk]
      exact (piece _).smul_mem _ hq
    · change b.repr (DirectSum.lof ℂ ℕ V n v) k • q ∈ _
      rw [hrepr n v k hk, zero_smul]
      exact (piece _).zero_mem
  · conv_lhs => rw [← b.sum_repr (DirectSum.lof ℂ ℕ V n v), TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun k _ => TensorProduct.smul_tmul _ _ _

/-- A homogeneous matrix gives a map of the total degree. -/
theorem sum_tmul_mem_gradedTensorDegreePiece {W : ℕ → Type} [∀ n, AddCommGroup (W n)]
    [∀ n, Module ℂ (W n)] {A K I : Type} [Ring A] [Algebra ℂ A] [Fintype K] [Fintype I]
    (piece : ℤ → Submodule ℂ A)
    (hmul : ∀ m n x y, x ∈ piece m → y ∈ piece n → x * y ∈ piece (m + n))
    (ε : I → ℕ) (c : ∀ i, W (ε i)) (δ : K → ℕ) (E : I → K → A) (w e : ℤ)
    (hE : ∀ i k, E i k ∈ piece (δ k - ε i + e)) (s : K → A) (hs : ∀ k, s k ∈ piece (w - δ k)) :
    ∑ i, DirectSum.lof ℂ ℕ W (ε i) (c i) ⊗ₜ[ℂ] ∑ k, s k * E i k ∈
      gradedTensorDegreePiece (V := W) piece (w + e) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  refine EquivariantLoop.lof_tmul_mem_gradedTensorDegreePiece _ _ _ _ _ ?_
  refine Submodule.sum_mem _ fun k _ => ?_
  have h := hmul _ _ _ _ (hs k) (hE i k)
  rwa [show w - (δ k : ℤ) + (δ k - ε i + e) = w + e - ε i by ring] at h

/-- Coordinates of a sum over a reindexed basis. -/
theorem coordinates_of_reindexed_basis {H A K L : Type} [AddCommGroup H] [Module ℂ H]
    [Ring A] [Algebra ℂ A] [Fintype K] [Fintype L] (B : Module.Basis L ℂ H) (e : K ≃ L)
    (v : K → H) (hv : ∀ α, v α = B (e α)) (u : L → A) (w : L → A)
    (h : ∑ l, B l ⊗ₜ[ℂ] u l = ∑ α, v α ⊗ₜ[ℂ] w (e α)) : u = w := by
  classical
  refine sum_basis_tmul_injective B (h.trans ?_)
  rw [← Equiv.sum_comp e fun l => B l ⊗ₜ[ℂ] w l]
  exact Finset.sum_congr rfl fun α _ => by rw [hv]

/-- Coordinates of a sum over a second basis, by the matrix of the change of basis. -/
theorem coordinates_of_change_of_basis {H A K L : Type} [AddCommGroup H] [Module ℂ H]
    [Ring A] [Algebra ℂ A] [Fintype K] [Fintype L] (B : Module.Basis L ℂ H) (B' : L → H)
    (M : Matrix L L ℂ) (hM : ∀ α, B' α = ∑ β, M β α • B β) (e : K ≃ L)
    (v : K → H) (hv : ∀ α, v α = B' (e α)) (u : L → A) (w : L → A)
    (h : ∑ l, B l ⊗ₜ[ℂ] u l = ∑ α, v α ⊗ₜ[ℂ] w (e α)) :
    u = fun β => ∑ α, M β α • w α := by
  classical
  refine sum_basis_tmul_injective B (h.trans ?_)
  rw [Finset.sum_congr rfl fun α _ => by rw [hv],
    Equiv.sum_comp e fun l => B' l ⊗ₜ[ℂ] w l]
  simp only [hM, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
    TensorProduct.smul_tmul _ _ _

end HodgeAtoms
