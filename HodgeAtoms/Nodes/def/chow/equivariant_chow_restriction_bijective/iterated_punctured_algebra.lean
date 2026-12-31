module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Rat.Defs
import TauCeti.LinearAlgebra.LinearEquiv.Basic

public noncomputable section

namespace HodgeAtoms.Stack

section IteratedPuncturedAlgebra

variable {r m : ℕ}

/-- Shift operator corresponding to multiplication by the `j`-th hyperplane class `H_j` on
a graded module indexed by multi-degrees `k : Fin r → Fin m`, truncated by `H_j^m = 0`. -/
def gradedHAction {r m : ℕ} (M : ℤ → Type*) [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)]
    (n : ℤ) (j : Fin r) :
    (∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ) + 1)) →ₗ[ℚ]
      (∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ))) where
  toFun α k :=
    if h : 0 < (k j : ℕ) then
      LinearEquiv.cast (R := ℚ) (M := M)
        (by
          classical
          have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
            (fun l => ((Function.update k j ⟨(k j : ℕ) - 1, by omega⟩ l : ℕ) : ℤ))
            (Finset.mem_univ j)
          have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
            (fun l => ((k l : ℕ) : ℤ)) (Finset.mem_univ j)
          have hsum :
              ∑ l ∈ Finset.univ.erase j,
                ((Function.update k j ⟨(k j : ℕ) - 1, by omega⟩ l : ℕ) : ℤ) =
              ∑ l ∈ Finset.univ.erase j, ((k l : ℕ) : ℤ) :=
            Finset.sum_congr rfl fun l hl => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
          rw [← h1, ← h2, hsum, Function.update_self]
          change n - (r : ℤ) * (m : ℤ) + ((((k j : ℕ) - 1 : ℕ) : ℤ) + _) + 1 = _
          omega)
        (α (Function.update k j ⟨(k j : ℕ) - 1, by omega⟩))
    else 0
  map_add' α β := by
    ext k
    dsimp only [Pi.add_apply]
    split_ifs with h
    · exact map_add _ _ _
    · simp
  map_smul' q α := by
    ext k
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs with h
    · exact map_smul _ _ _
    · simp

/-- Coordinate formula for `gradedHAction` at a multi-index with positive `j`-th entry. -/
theorem gradedHAction_apply_pos {r m : ℕ} (M : ℤ → Type*)
    [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)]
    (n : ℤ) (j : Fin r)
    (α : ∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ) + 1))
    (k : Fin r → Fin m) (h : 0 < (k j : ℕ))
    (hdeg : n - (r : ℤ) * (m : ℤ) +
        (∑ l : Fin r, ((Function.update k j ⟨(k j : ℕ) - 1, by omega⟩ l : ℕ) : ℤ)) + 1 =
      n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ)) :
    gradedHAction M n j α k =
      LinearEquiv.cast (R := ℚ) (M := M) hdeg
        (α (Function.update k j ⟨(k j : ℕ) - 1, by omega⟩)) := by
  change (if h' : 0 < (k j : ℕ) then _ else 0) = _
  rw [dite_eq_left h]

/-- Coordinate formula for `gradedHAction` at a multi-index with zero `j`-th entry. -/
theorem gradedHAction_apply_zero {r m : ℕ} (M : ℤ → Type*)
    [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)]
    (n : ℤ) (j : Fin r)
    (α : ∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ) + 1))
    (k : Fin r → Fin m) (h : (k j : ℕ) = 0) :
    gradedHAction M n j α k = 0 := by
  change (if h' : 0 < (k j : ℕ) then _ else 0) = _
  rw [dite_eq_right (by omega : ¬ 0 < (k j : ℕ))]

/-- Componentwise action of a degree-`(-1)` graded operator `c` on a multi-indexed product. -/
def gradedCAction {r m : ℕ} (M : ℤ → Type*) [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)]
    (c : ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1)) (n : ℤ) :
    (∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ) + 1)) →ₗ[ℚ]
      (∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ))) where
  toFun α k :=
    LinearEquiv.cast (R := ℚ) (M := M)
      (add_sub_cancel_right (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ)) 1)
      (c _ (α k))
  map_add' α β := by
    ext k
    dsimp only [Pi.add_apply]
    rw [map_add, map_add]
  map_smul' q α := by
    ext k
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [map_smul, map_smul]

/-- Coordinate formula for `gradedCAction`. -/
theorem gradedCAction_apply {r m : ℕ} (M : ℤ → Type*)
    [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)]
    (c : ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1)) (n : ℤ)
    (α : ∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ) + 1))
    (k : Fin r → Fin m) :
    gradedCAction M c n α k =
      LinearEquiv.cast (R := ℚ) (M := M)
        (add_sub_cancel_right (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ)) 1)
        (c _ (α k)) := by
  rfl

/-- Inclusion of `M (n - r * m)` into the zero multi-index summand of the multi-indexed product. -/
def gradedZeroIncl {r m : ℕ} (hm : 0 < m)
    (M : ℤ → Type*) [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)] (n : ℤ) :
    M (n - (r : ℤ) * (m : ℤ)) →ₗ[ℚ]
      (∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ))) where
  toFun x k :=
    if hk : k = fun _ => ⟨0, hm⟩ then
      LinearEquiv.cast (R := ℚ) (M := M)
        (by rw [hk]; simp) x
    else 0
  map_add' x y := by
    ext k
    dsimp only [Pi.add_apply]
    split_ifs with hk
    · exact map_add _ _ _
    · simp
  map_smul' q x := by
    ext k
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs with hk
    · exact map_smul _ _ _
    · simp

/-- Coordinate formula for `gradedZeroIncl` at the zero multi-index. -/
theorem gradedZeroIncl_apply_zero {r m : ℕ} (hm : 0 < m)
    (M : ℤ → Type*) [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)] (n : ℤ)
    (x : M (n - (r : ℤ) * (m : ℤ)))
    (hdeg : n - (r : ℤ) * (m : ℤ) =
      n - (r : ℤ) * (m : ℤ) + ∑ _l : Fin r, (((⟨0, hm⟩ : Fin m) : ℕ) : ℤ)) :
    gradedZeroIncl hm M n x (fun _ => ⟨0, hm⟩) =
      LinearEquiv.cast (R := ℚ) (M := M) hdeg x := by
  change (if hk : (fun _ : Fin r => (⟨0, hm⟩ : Fin m)) = fun _ => ⟨0, hm⟩ then _ else 0) = _
  rw [dite_eq_left rfl]

/-- Coordinate formula for `gradedZeroIncl` at any nonzero multi-index. -/
theorem gradedZeroIncl_apply_ne {r m : ℕ} (hm : 0 < m)
    (M : ℤ → Type*) [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)] (n : ℤ)
    (x : M (n - (r : ℤ) * (m : ℤ)))
    (k : Fin r → Fin m) (hk : k ≠ fun _ => ⟨0, hm⟩) :
    gradedZeroIncl hm M n x k = 0 := by
  change (if hk' : k = fun _ => ⟨0, hm⟩ then _ else 0) = _
  rw [dite_eq_right hk]

/-- Pure linear-algebra isomorphism for the quotient of a truncated polynomial algebra
over a graded `ℚ`-vector space modulo an invertible linear system of relations
`c_i - ∑_j A_{ij} H_j` when degrees `≥ n - r * m + m` vanish. -/
theorem gradedQuotient_bijective_of_invertible_matrix
    {r m : ℕ} (hm : 0 < m)
    (M : ℤ → Type*) [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)]
    (c : Fin r → ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1))
    (hc_comm : ∀ (i j : Fin r) (d : ℤ) (x : M d),
      c i (d - 1) (c j d x) = c j (d - 1) (c i d x))
    (A : Matrix (Fin r) (Fin r) ℚ) (hA : IsUnit A.det)
    (n : ℤ)
    (hvanish : ∀ d : ℤ, n - (r : ℤ) * (m : ℤ) + (m : ℤ) ≤ d → Subsingleton (M d)) :
    let K : Submodule ℚ
        (∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ))) :=
      ⨆ i : Fin r, LinearMap.range
        (gradedCAction M (c i) n - ∑ j : Fin r, A i j • gradedHAction M n j)
    Function.Bijective ((Submodule.mkQ K).comp (gradedZeroIncl hm M n)) := by
  classical
  intro K
  let Idx := Fin r → Fin m
  let deg (k : Idx) : ℤ := n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ)
  let Base := ∀ k : Idx, M (deg k)
  let Shift := ∀ k : Idx, M (deg k + 1)
  have hdeg_pred : ∀ (k : Idx) (j : Fin r) (h : 0 < (k j : ℕ)),
      deg (Function.update k j ⟨(k j : ℕ) - 1, by omega⟩) + 1 = deg k := by
    intro k j h
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
      (fun l => ((Function.update k j ⟨(k j : ℕ) - 1, by omega⟩ l : ℕ) : ℤ)) (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
      (fun l => ((k l : ℕ) : ℤ)) (Finset.mem_univ j)
    have hsum :
        ∑ l ∈ Finset.univ.erase j,
          ((Function.update k j ⟨(k j : ℕ) - 1, by omega⟩ l : ℕ) : ℤ) =
        ∑ l ∈ Finset.univ.erase j, ((k l : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    dsimp only [deg]
    rw [← h1, ← h2, hsum, Function.update_self]
    change n - (r : ℤ) * (m : ℤ) + ((((k j : ℕ) - 1 : ℕ) : ℤ) + _) + 1 = _
    omega
  have hdeg_zero : n - (r : ℤ) * (m : ℤ) =
      n - (r : ℤ) * (m : ℤ) + ∑ _l : Fin r, (((⟨0, hm⟩ : Fin m) : ℕ) : ℤ) := by
    simp
  let B : Matrix (Fin r) (Fin r) ℚ := A⁻¹
  have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hA
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hA
  let cTilde : Fin r → ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1) :=
    fun j d => ∑ i : Fin r, B j i • c i d
  have hcTilde_comm : ∀ (j₁ j₂ : Fin r) (d : ℤ) (x : M d),
      cTilde j₁ (d - 1) (cTilde j₂ d x) = cTilde j₂ (d - 1) (cTilde j₁ d x) := by
    intro j₁ j₂ d x
    simp only [cTilde, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₁ _ => ?_
    rw [mul_comm, hc_comm i₁ i₂ d x]
  let rel : Fin r → Shift →ₗ[ℚ] Base :=
    fun i => gradedCAction M (c i) n - ∑ j : Fin r, A i j • gradedHAction M n j
  let rel' : Fin r → Shift →ₗ[ℚ] Base :=
    fun j => gradedCAction M (cTilde j) n - gradedHAction M n j
  have hpiSum : ∀ {ι : Type} (s : Finset ι)
      (f : ι → (k : Fin r → Fin m) → M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ)))
      (k : Fin r → Fin m),
      (∑ x ∈ s, f x) k = ∑ x ∈ s, f x k := by
    intro ι s f k
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg (f a k + ·) ih
  have hrel'_eq : ∀ j : Fin r, rel' j = ∑ i : Fin r, B j i • rel i := by
    intro j
    apply LinearMap.ext
    intro α
    funext k
    simp only [rel', rel, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_sub, Finset.sum_sub_distrib, Pi.sub_apply]
    congr 1
    · rw [hpiSum Finset.univ (fun i => B j i • gradedCAction M (c i) n α) k, gradedCAction_apply]
      simp only [cTilde, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change B j i • LinearEquiv.cast _ (c i _ (α k)) = B j i • gradedCAction M (c i) n α k
      rw [gradedCAction_apply]
    · rw [hpiSum Finset.univ
        (fun i => B j i • ∑ l : Fin r, A i l • gradedHAction M n l α) k]
      have hrhs :
          ∑ i : Fin r, (B j i • ∑ l : Fin r, A i l • gradedHAction M n l α) k =
            ∑ i : Fin r, B j i • ∑ l : Fin r, A i l • gradedHAction M n l α k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change B j i • (∑ l : Fin r, A i l • gradedHAction M n l α) k = _
        rw [hpiSum Finset.univ (fun l => A i l • gradedHAction M n l α) k]
        rfl
      rw [hrhs]
      have hswap :
          ∑ i : Fin r, B j i • ∑ l : Fin r, A i l • gradedHAction M n l α k =
            ∑ l : Fin r, (∑ i : Fin r, B j i * A i l) • gradedHAction M n l α k := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_smul]
      rw [hswap]
      have hmat : ∀ l : Fin r, (∑ i : Fin r, B j i * A i l) = if j = l then 1 else 0 := by
        intro l
        have hjl := congrArg (fun M : Matrix (Fin r) (Fin r) ℚ => M j l) hBA
        simpa [Matrix.mul_apply, Matrix.one_apply] using hjl
      simp only [hmat, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hrel_eq : ∀ i : Fin r, rel i = ∑ j : Fin r, A i j • rel' j := by
    intro i
    apply LinearMap.ext
    intro α
    funext k
    simp only [rel', rel, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_sub, Finset.sum_sub_distrib, Pi.sub_apply]
    congr 1
    rw [hpiSum Finset.univ (fun j => A i j • gradedCAction M (cTilde j) n α) k]
    have hrhs :
        ∑ j : Fin r, (A i j • gradedCAction M (cTilde j) n α) k =
          ∑ j : Fin r, A i j • gradedCAction M (cTilde j) n α k := rfl
    rw [hrhs]
    have hswap :
        ∑ j : Fin r, A i j • gradedCAction M (cTilde j) n α k =
          ∑ i' : Fin r, (∑ j : Fin r, A i j * B j i') • gradedCAction M (c i') n α k := by
      simp only [gradedCAction_apply, cTilde, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_smul]
    rw [hswap]
    have hmat : ∀ i' : Fin r, (∑ j : Fin r, A i j * B j i') = if i = i' then 1 else 0 := by
      intro i'
      have hii' := congrArg (fun M : Matrix (Fin r) (Fin r) ℚ => M i i') hAB
      simpa [Matrix.mul_apply, Matrix.one_apply] using hii'
    simp only [hmat, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hK_eq : K = ⨆ j : Fin r, LinearMap.range (rel' j) := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro _ ⟨α, rfl⟩
      change rel i α ∈ _
      rw [hrel_eq i, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (le_iSup (fun j => LinearMap.range (rel' j)) j ⟨α, rfl⟩)
    · refine iSup_le fun j => ?_
      rintro _ ⟨α, rfl⟩
      rw [hrel'_eq j, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (le_iSup (fun i => LinearMap.range (rel i)) i ⟨α, rfl⟩)
  -- Helper: iterate a single degree-(-1) linear map
  let iterOne (f : ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1)) :
      (e : ℕ) → (d : ℤ) → M d →ₗ[ℚ] M (d - (e : ℤ)) :=
    Nat.rec
      (fun d => (LinearEquiv.cast (R := ℚ) (M := M) (by omega : d = d - ((0 : ℕ) : ℤ))).toLinearMap)
      (fun e ih d =>
        (LinearEquiv.cast (R := ℚ) (M := M)
          (by omega : d - (e : ℤ) - 1 = d - (((e + 1 : ℕ) : ℤ)))).toLinearMap.comp
          ((f (d - (e : ℤ))).comp (ih d)))
  have hiterOne_zero : ∀ (f : ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1)) (d : ℤ) (x : M d),
      iterOne f 0 d x = LinearEquiv.cast (R := ℚ) (M := M) (by omega : d = d - ((0 : ℕ) : ℤ)) x :=
    fun _ _ _ => rfl
  have hiterOne_succ : ∀ (f : ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1)) (e : ℕ) (d : ℤ) (x : M d),
      iterOne f (e + 1) d x =
        LinearEquiv.cast (R := ℚ) (M := M) (by omega : d - (e : ℤ) - 1 = d - (((e + 1 : ℕ) : ℤ)))
          (f (d - (e : ℤ)) (iterOne f e d x)) :=
    fun _ _ _ _ => rfl
  have hiterOne_cast : ∀ (f : ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1)) (e : ℕ) {d₁ d₂ : ℤ}
      (hd : d₁ = d₂) (x : M d₁),
      iterOne f e d₂ (LinearEquiv.cast (R := ℚ) (M := M) hd x) =
        LinearEquiv.cast (R := ℚ) (M := M) (by omega : d₁ - (e : ℤ) = d₂ - (e : ℤ))
          (iterOne f e d₁ x) := by
    intro f e d₁ d₂ hd x
    subst hd
    simp
  have hiterOne_comm : ∀ (f g : ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1))
      (hfg : ∀ d x, f (d - 1) (g d x) = g (d - 1) (f d x))
      (e : ℕ) (d : ℤ) (x : M (d + 1)),
      iterOne f e d (LinearEquiv.cast (R := ℚ) (M := M) (add_sub_cancel_right d 1) (g (d + 1) x)) =
        LinearEquiv.cast (R := ℚ) (M := M) (by omega : d + 1 - (e : ℤ) - 1 = d - (e : ℤ))
          (g (d + 1 - (e : ℤ)) (iterOne f e (d + 1) x)) := by
    intro f g hfg e
    induction e with
    | zero =>
      intro d x
      rw [hiterOne_zero, hiterOne_zero, LinearEquiv.cast_cast]
      have hg_cast : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) (y : M d₁),
          g d₂ (LinearEquiv.cast (R := ℚ) (M := M) h y) =
            LinearEquiv.cast (R := ℚ) (M := M) (by omega : d₁ - 1 = d₂ - 1) (g d₁ y) := by
        intro d₁ d₂ h y
        subst h
        simp
      rw [hg_cast, LinearEquiv.cast_cast]
    | succ e ih =>
      intro d x
      rw [hiterOne_succ, ih d x]
      have hf_cast : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) (y : M d₁),
          f d₂ (LinearEquiv.cast (R := ℚ) (M := M) h y) =
            LinearEquiv.cast (R := ℚ) (M := M) (by omega : d₁ - 1 = d₂ - 1) (f d₁ y) := by
        intro d₁ d₂ h y
        subst h
        simp
      have hg_cast : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) (y : M d₁),
          g d₂ (LinearEquiv.cast (R := ℚ) (M := M) h y) =
            LinearEquiv.cast (R := ℚ) (M := M) (by omega : d₁ - 1 = d₂ - 1) (g d₁ y) := by
        intro d₁ d₂ h y
        subst h
        simp
      rw [hf_cast, LinearEquiv.cast_cast, hfg, hiterOne_succ, hg_cast, LinearEquiv.cast_cast]
  have hiterOne_succ_left : ∀ (f : ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1)) (e : ℕ) (d : ℤ) (x : M (d + 1)),
      iterOne f e d (LinearEquiv.cast (R := ℚ) (M := M) (add_sub_cancel_right d 1) (f (d + 1) x)) =
        LinearEquiv.cast (R := ℚ) (M := M) (by omega : d + 1 - ((e + 1 : ℕ) : ℤ) = d - (e : ℤ))
          (iterOne f (e + 1) (d + 1) x) := by
    intro f e d x
    rw [hiterOne_comm f f (fun _ _ => rfl) e d x, hiterOne_succ, LinearEquiv.cast_cast]
  -- Helper: multi-index iterated operator by recursion on `l`
  let multiIter : ∀ {l : ℕ} (_f : Fin l → ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1))
      (k : Fin l → ℕ) (d : ℤ), M d →ₗ[ℚ] M (d - ∑ j : Fin l, (k j : ℤ)) :=
    @Nat.rec (fun l => (Fin l → ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1)) → (k : Fin l → ℕ) → (d : ℤ) →
        M d →ₗ[ℚ] M (d - ∑ j : Fin l, (k j : ℤ)))
      (fun _ _ d => (LinearEquiv.cast (R := ℚ) (M := M) (by simp)).toLinearMap)
      (fun l ih f k d =>
        (LinearEquiv.cast (R := ℚ) (M := M)
          (by
            rw [Fin.sum_univ_castSucc]
            ring : d - (k (Fin.last l) : ℤ) - ∑ j : Fin l, (k j.castSucc : ℤ) =
              d - ∑ j : Fin (l + 1), (k j : ℤ))).toLinearMap.comp
          ((ih (fun j => f j.castSucc) (fun j => k j.castSucc) (d - (k (Fin.last l) : ℤ))).comp
            (iterOne (f (Fin.last l)) (k (Fin.last l)) d)))
  have hmultiIter_zero : ∀ {l : ℕ} (f : Fin l → ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1)) (d : ℤ) (x : M d),
      multiIter f (fun _ => 0) d x =
        LinearEquiv.cast (R := ℚ) (M := M) (by simp) x := by
    intro l
    induction l with
    | zero => intro f d x; rfl
    | succ l ih =>
      intro f d x
      change LinearEquiv.cast (R := ℚ) (M := M) (by simp)
          (multiIter (fun j => f j.castSucc) (fun _ => 0) (d - ((0 : ℕ) : ℤ))
            (iterOne (f (Fin.last l)) 0 d x)) = _
      rw [ih, hiterOne_zero, LinearEquiv.cast_cast, LinearEquiv.cast_cast]
  have hmultiIter_cast : ∀ {l : ℕ} (f : Fin l → ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1))
      (k : Fin l → ℕ) {d₁ d₂ : ℤ} (hd : d₁ = d₂) (x : M d₁),
      multiIter f k d₂ (LinearEquiv.cast (R := ℚ) (M := M) hd x) =
        LinearEquiv.cast (R := ℚ) (M := M)
          (by rw [hd] : d₁ - ∑ j : Fin l, (k j : ℤ) = d₂ - ∑ j : Fin l, (k j : ℤ))
          (multiIter f k d₁ x) := by
    intro l f k d₁ d₂ hd x
    subst hd
    simp
  have hiterOne_congr : ∀ (f : ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1)) {e₁ e₂ : ℕ} (he : e₁ = e₂)
      (d : ℤ) (x : M d),
      iterOne f e₁ d x =
        LinearEquiv.cast (R := ℚ) (M := M) (by subst he; rfl) (iterOne f e₂ d x) := by
    intro f e₁ e₂ he d x
    subst he
    simp
  have hmultiIter_congr : ∀ {l : ℕ} (f : Fin l → ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1))
      {k₁ k₂ : Fin l → ℕ} (hk : k₁ = k₂) (d : ℤ) (x : M d),
      multiIter f k₁ d x =
        LinearEquiv.cast (R := ℚ) (M := M) (by subst hk; rfl) (multiIter f k₂ d x) := by
    intro l f k₁ k₂ hk d x
    subst hk
    simp
  have hmultiIter_succ : ∀ {l : ℕ} (f : Fin (l + 1) → ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1))
      (k : Fin (l + 1) → ℕ) (d : ℤ) (x : M d),
      multiIter f k d x =
        LinearEquiv.cast (R := ℚ) (M := M)
          (by rw [Fin.sum_univ_castSucc]; ring)
          (multiIter (fun j => f j.castSucc) (fun j => k j.castSucc) (d - (k (Fin.last l) : ℤ))
            (iterOne (f (Fin.last l)) (k (Fin.last l)) d x)) :=
    fun _ _ _ _ => rfl
  have hmultiIter_update_succ : ∀ {l : ℕ} (f : Fin l → ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1))
      (hf_comm : ∀ i j d x, f i (d - 1) (f j d x) = f j (d - 1) (f i d x))
      (k : Fin l → ℕ) (j : Fin l) (d : ℤ) (x : M (d + 1)),
      multiIter f k d
        (LinearEquiv.cast (R := ℚ) (M := M) (add_sub_cancel_right d 1) (f j (d + 1) x)) =
      LinearEquiv.cast (R := ℚ) (M := M)
        (by
          have hsum : ∑ i : Fin l, ((Function.update k j (k j + 1) i : ℕ) : ℤ) =
              (∑ i : Fin l, (k i : ℤ)) + 1 := by
            have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin l))
              (fun i => ((Function.update k j (k j + 1) i : ℕ) : ℤ)) (Finset.mem_univ j)
            have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin l))
              (fun i => (k i : ℤ)) (Finset.mem_univ j)
            have hs : ∑ i ∈ Finset.univ.erase j, ((Function.update k j (k j + 1) i : ℕ) : ℤ) =
                ∑ i ∈ Finset.univ.erase j, (k i : ℤ) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [← h1, ← h2, hs, Function.update_self]
            push_cast
            ring
          omega)
        (multiIter f (Function.update k j (k j + 1)) (d + 1) x) := by
    intro l
    induction l with
    | zero => intro _ _ _ j; exact j.elim0
    | succ l ih =>
      intro f hf_comm k j d x
      refine Fin.lastCases ?_ ?_ j
      · -- j = Fin.last l
        rw [hmultiIter_succ, hmultiIter_succ]
        have hku : (fun i : Fin l => Function.update k (Fin.last l) (k (Fin.last l) + 1) i.castSucc) =
            (fun i : Fin l => k i.castSucc) := by
          ext i
          exact Function.update_of_ne (Fin.castSucc_ne_last i) _ _
        have hkl : Function.update k (Fin.last l) (k (Fin.last l) + 1) (Fin.last l) =
            k (Fin.last l) + 1 := Function.update_self _ _ _
        rw [hiterOne_succ_left, hmultiIter_cast, LinearEquiv.cast_cast, LinearEquiv.cast_cast]
        rw [hiterOne_congr (f (Fin.last l)) hkl (d + 1) x, hmultiIter_cast, LinearEquiv.cast_cast]
        rw [hmultiIter_congr (fun i => f i.castSucc) hku _ _, LinearEquiv.cast_cast]
      · -- j = j'.castSucc
        intro j'
        rw [hmultiIter_succ, hmultiIter_succ]
        have hku : (fun i : Fin l => Function.update k j'.castSucc (k j'.castSucc + 1) i.castSucc) =
            Function.update (fun i : Fin l => k i.castSucc) j' (k j'.castSucc + 1) := by
          ext i
          by_cases hi : i = j'
          · subst i; simp
          · have hne : i.castSucc ≠ j'.castSucc := fun h => hi (Fin.castSucc_injective l h)
            simp [Function.update_of_ne hi, Function.update_of_ne hne]
        have hkl : Function.update k j'.castSucc (k j'.castSucc + 1) (Fin.last l) =
            k (Fin.last l) := Function.update_of_ne (Fin.castSucc_ne_last j').symm _ _
        rw [hiterOne_comm (f (Fin.last l)) (f j'.castSucc) (hf_comm (Fin.last l) j'.castSucc)]
        have hstep := ih (fun i => f i.castSucc) (fun i₁ i₂ => hf_comm i₁.castSucc i₂.castSucc)
          (fun i => k i.castSucc) j' (d - (k (Fin.last l) : ℤ))
          (LinearEquiv.cast (R := ℚ) (M := M) (by omega)
            (iterOne (f (Fin.last l)) (k (Fin.last l)) (d + 1) x))
        have hf_cast : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) (y : M d₁),
            f j'.castSucc d₂ (LinearEquiv.cast (R := ℚ) (M := M) h y) =
              LinearEquiv.cast (R := ℚ) (M := M) (by omega : d₁ - 1 = d₂ - 1) (f j'.castSucc d₁ y) := by
          intro d₁ d₂ h y
          subst h
          simp
        rw [hf_cast, LinearEquiv.cast_cast] at hstep
        rw [hstep, hmultiIter_cast, LinearEquiv.cast_cast, LinearEquiv.cast_cast]
        rw [hiterOne_congr (f (Fin.last l)) hkl (d + 1) x, hmultiIter_cast, LinearEquiv.cast_cast]
        rw [hmultiIter_congr (fun i => f i.castSucc) hku _ _, LinearEquiv.cast_cast,
          LinearEquiv.cast_cast]
  have hcast_dep : ∀ {f : Idx → ℤ} (g : ∀ a : Idx, M (f a)) {a b : Idx} (hab : a = b)
      (hd : f a = f b),
      LinearEquiv.cast (R := ℚ) (M := M) hd (g a) = g b := by
    intro f g a b hab hd
    subst hab
    simp
  -- Define `cTildePow k : M (deg k) →ₗ[ℚ] M (n - r * m)`
  let cTildePow (k : Idx) : M (deg k) →ₗ[ℚ] M (n - (r : ℤ) * (m : ℤ)) :=
    (LinearEquiv.cast (R := ℚ) (M := M)
      (by simp [deg] : deg k - ∑ j : Fin r, ((k j : ℕ) : ℤ) = n - (r : ℤ) * (m : ℤ))).toLinearMap.comp
      (multiIter cTilde (fun j => (k j : ℕ)) (deg k))
  let Ψ : Base →ₗ[ℚ] M (n - (r : ℤ) * (m : ℤ)) :=
    { toFun := fun β => ∑ k : Idx, cTildePow k (β k)
      map_add' := fun α β => by
        change ∑ k : Idx, cTildePow k (α k + β k) = _
        simp only [map_add, Finset.sum_add_distrib]
      map_smul' := fun q α => by
        change ∑ k : Idx, cTildePow k (q • α k) = q • ∑ k : Idx, cTildePow k (α k)
        simp only [map_smul, Finset.smul_sum] }
  -- Property 1: `Ψ (gradedZeroIncl hm M n x) = x`
  have hΨ_incl : ∀ x : M (n - (r : ℤ) * (m : ℤ)), Ψ (gradedZeroIncl hm M n x) = x := by
    intro x
    change ∑ k : Idx, cTildePow k (gradedZeroIncl hm M n x k) = x
    let k0 : Idx := fun _ => ⟨0, hm⟩
    rw [Finset.sum_eq_single k0]
    · simp only [cTildePow, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, k0]
      rw [gradedZeroIncl_apply_zero hm M n x hdeg_zero]
      change LinearEquiv.cast _ (multiIter cTilde (fun _ => 0) _ _) = _
      rw [hmultiIter_zero, LinearEquiv.cast_cast, LinearEquiv.cast_cast,
        LinearEquiv.cast_refl_apply]
    · intro k _ hk
      rw [gradedZeroIncl_apply_ne hm M n x k hk, map_zero]
    · intro hmem; exact (hmem (Finset.mem_univ k0)).elim
  -- Property 2: `K ≤ LinearMap.ker Ψ`
  have hΨ_rel' : ∀ (j : Fin r) (α : Shift), Ψ (rel' j α) = 0 := by
    intro j α
    change ∑ k : Idx, cTildePow k (rel' j α k) = 0
    simp only [rel', LinearMap.sub_apply, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
    -- Split the first sum into `k j = m - 1` (vanishing!) and `k j < m - 1`
    -- Split the second sum into `k j = 0` (zero!) and `0 < k j`
    have hsum1 :
        ∑ k : Idx, cTildePow k (gradedCAction M (cTilde j) n α k) =
          ∑ k ∈ Finset.univ.filter (fun k : Idx => (k j : ℕ) + 1 < m),
            cTildePow k (gradedCAction M (cTilde j) n α k) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      have hkm : (k j : ℕ) = m - 1 := by omega
      have hd_ge : n - (r : ℤ) * (m : ℤ) + (m : ℤ) ≤ deg k + 1 := by
        have hle : ((k j : ℕ) : ℤ) ≤ ∑ l : Fin r, ((k l : ℕ) : ℤ) :=
          Finset.single_le_sum (f := fun l : Fin r => ((k l : ℕ) : ℤ))
            (fun l _ => Nat.cast_nonneg _) (Finset.mem_univ j)
        dsimp only [deg]
        omega
      have : Subsingleton (M (deg k + 1)) := hvanish (deg k + 1) hd_ge
      have hα0 : α k = 0 := Subsingleton.elim _ _
      rw [gradedCAction_apply, hα0, map_zero, map_zero, map_zero]
    have hsum2 :
        ∑ k : Idx, cTildePow k (gradedHAction M n j α k) =
          ∑ k ∈ Finset.univ.filter (fun k : Idx => 0 < (k j : ℕ)),
            cTildePow k (gradedHAction M n j α k) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hk
      rw [gradedHAction_apply_zero M n j α k hk, map_zero]
    rw [hsum1, hsum2, sub_eq_zero]
    -- Bijection `k ↦ Function.update k j ⟨k j + 1, _⟩` between `k j + 1 < m` and `0 < k j`
    refine Finset.sum_nbij'
      (fun k => if h : (k j : ℕ) + 1 < m then Function.update k j ⟨(k j : ℕ) + 1, h⟩ else k)
      (fun k => if h : 0 < (k j : ℕ) then Function.update k j ⟨(k j : ℕ) - 1, by omega⟩ else k)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [dite_eq_left hk, Function.update_self]
      dsimp only
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [dite_eq_left hk, Function.update_self]
      dsimp only
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [dite_eq_left hk]
      have hpos : 0 < ((Function.update k j ⟨(k j : ℕ) + 1, hk⟩ j : Fin m) : ℕ) := by
        rw [Function.update_self]; dsimp only; omega
      rw [dite_eq_left hpos, Function.update_idem]
      funext l
      by_cases hl : l = j
      · subst l
        simp only [Function.update_self]
        ext; dsimp only; omega
      · simp [Function.update_of_ne hl]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [dite_eq_left hk]
      have hlt : ((Function.update k j ⟨(k j : ℕ) - 1, by omega⟩ j : Fin m) : ℕ) + 1 < m := by
        rw [Function.update_self]; dsimp only; omega
      rw [dite_eq_left hlt, Function.update_idem]
      funext l
      by_cases hl : l = j
      · subst l
        simp only [Function.update_self]
        ext; dsimp only; omega
      · simp [Function.update_of_ne hl]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [dite_eq_left hk]
      set k1 : Idx := Function.update k j ⟨(k j : ℕ) + 1, hk⟩
      have hk1_pos : 0 < (k1 j : ℕ) := by
        simp only [k1, Function.update_self]; omega
      rw [gradedHAction_apply_pos M n j α k1 hk1_pos (hdeg_pred k1 j hk1_pos)]
      have hk1_pred : Function.update k1 j ⟨(k1 j : ℕ) - 1, by omega⟩ = k := by
        funext l
        by_cases hl : l = j
        · subst l
          simp only [k1, Function.update_self]
          ext; dsimp only; omega
        · simp [k1, Function.update_of_ne hl]
      -- Now match `cTildePow k (gradedCAction ...)` and `cTildePow k1 (cast (α k))`
      simp only [cTildePow, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, gradedCAction_apply]
      rw [hmultiIter_update_succ cTilde hcTilde_comm (fun l => (k l : ℕ)) j (deg k) (α k)]
      rw [LinearEquiv.cast_cast]
      have hk1_nat : (fun l : Fin r => (k1 l : ℕ)) =
          Function.update (fun l : Fin r => (k l : ℕ)) j ((k j : ℕ) + 1) := by
        funext l
        by_cases hl : l = j
        · subst l; simp [k1]
        · simp [k1, Function.update_of_ne hl]
      have h_eq :
          LinearEquiv.cast (R := ℚ) (M := M) (hdeg_pred k1 j hk1_pos)
            (α (Function.update k1 j ⟨(k1 j : ℕ) - 1, by omega⟩)) =
          LinearEquiv.cast (R := ℚ) (M := M)
            (by rw [← hk1_pred]; exact hdeg_pred k1 j hk1_pos) (α k) := by
        have hstep := hcast_dep (f := fun a : Idx => deg a + 1) α hk1_pred (by rw [hk1_pred])
        rw [← hstep, LinearEquiv.cast_cast]
      rw [h_eq, hmultiIter_cast, LinearEquiv.cast_cast]
      rw [hmultiIter_congr cTilde hk1_nat.symm (deg k + 1) (α k), LinearEquiv.cast_cast]
  have hK_le_ker : K ≤ LinearMap.ker Ψ := by
    rw [hK_eq]
    refine iSup_le fun j => ?_
    rintro _ ⟨α, rfl⟩
    exact hΨ_rel' j α
  -- Injectivity of `(Submodule.mkQ K).comp (gradedZeroIncl hm M n)`
  have hinj : Function.Injective ((Submodule.mkQ K).comp (gradedZeroIncl hm M n)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    have h0 : Ψ (gradedZeroIncl hm M n x) = 0 := hK_le_ker hx
    rwa [hΨ_incl x] at h0
  -- Surjectivity: show every `Pi.single k v - gradedZeroIncl hm M n (cTildePow k v) ∈ K`
  have hsingle_mem : ∀ (s : ℕ) (k : Idx) (hs : ∑ j : Fin r, (k j : ℕ) = s) (v : M (deg k)),
      Pi.single k v - gradedZeroIncl hm M n (cTildePow k v) ∈ K := by
    intro s
    induction s with
    | zero =>
      intro k hs v
      have hk0 : k = fun _ => ⟨0, hm⟩ := by
        ext j
        have hle : (k j : ℕ) ≤ ∑ l : Fin r, (k l : ℕ) :=
          Finset.single_le_sum (f := fun l : Fin r => (k l : ℕ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        dsimp only
        omega
      have heq : Pi.single k v = gradedZeroIncl hm M n (cTildePow k v) := by
        ext l
        by_cases hl : l = k
        · subst l
          rw [Pi.single_eq_same]
          subst hk0
          rw [gradedZeroIncl_apply_zero hm M n _ hdeg_zero]
          simp only [cTildePow, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          change v = LinearEquiv.cast _ (LinearEquiv.cast _ (multiIter cTilde (fun _ => 0) _ v))
          rw [hmultiIter_zero, LinearEquiv.cast_cast, LinearEquiv.cast_cast,
            LinearEquiv.cast_refl_apply]
        · rw [Pi.single_eq_of_ne hl]
          rw [gradedZeroIncl_apply_ne hm M n _ l (by rwa [← hk0])]
      rw [heq, sub_self]
      exact Submodule.zero_mem K
    | succ s ih =>
      intro k hs v
      have hex : ∃ j : Fin r, 0 < (k j : ℕ) := by
        by_contra hall
        push Not at hall
        have hz : ∑ j : Fin r, (k j : ℕ) = 0 :=
          Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      obtain ⟨j, hj⟩ := hex
      let k' : Idx := Function.update k j ⟨(k j : ℕ) - 1, by omega⟩
      have hk'_sum : ∑ l : Fin r, (k' l : ℕ) = s := by
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin r)) (fun l => (k' l : ℕ))
          (Finset.mem_univ j)
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin r)) (fun l => (k l : ℕ))
          (Finset.mem_univ j)
        have hsame : ∑ l ∈ Finset.univ.erase j, (k' l : ℕ) =
            ∑ l ∈ Finset.univ.erase j, (k l : ℕ) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          simp [k', Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        have hk'j : (k' j : ℕ) = (k j : ℕ) - 1 := by simp [k']
        omega
      have hdeg_k' : deg k' + 1 = deg k := hdeg_pred k j hj
      let v' : M (deg k' + 1) := LinearEquiv.cast (R := ℚ) (M := M) hdeg_k'.symm v
      let α : Shift := Pi.single k' v'
      have hrel_mem : rel' j α ∈ K := by
        rw [hK_eq]
        exact le_iSup (fun j => LinearMap.range (rel' j)) j ⟨α, rfl⟩
      -- Compute `rel' j α = Pi.single k' w' - Pi.single k v`
      let w' : M (deg k') :=
        LinearEquiv.cast (R := ℚ) (M := M) (add_sub_cancel_right (deg k') 1)
          (cTilde j (deg k' + 1) v')
      have hrel_val : rel' j α = Pi.single k' w' - Pi.single k v := by
        ext l
        simp only [rel', LinearMap.sub_apply, Pi.sub_apply]
        congr 1
        · rw [gradedCAction_apply]
          by_cases hl : l = k'
          · subst l
            simp only [α, Pi.single_eq_same, w']
            rfl
          · simp only [α, Pi.single_eq_of_ne hl, map_zero]
        · by_cases hl : l = k
          · subst l
            rw [Pi.single_eq_same, gradedHAction_apply_pos M n j α k hj (hdeg_pred k j hj)]
            have hαk' : α (Function.update k j ⟨(k j : ℕ) - 1, by omega⟩) = v' :=
              Pi.single_eq_same (M := fun a : Idx => M (deg a + 1)) k' v'
            rw [hαk']
            simp only [v', LinearEquiv.cast_cast, LinearEquiv.cast_refl_apply]
          · rw [Pi.single_eq_of_ne hl]
            by_cases hlj : 0 < (l j : ℕ)
            · rw [gradedHAction_apply_pos M n j α l hlj (hdeg_pred l j hlj)]
              have hne : Function.update l j ⟨(l j : ℕ) - 1, by omega⟩ ≠ k' := by
                intro heq
                apply hl
                funext i
                by_cases hi : i = j
                · subst i
                  have hval := congrArg (fun f : Idx => (f j : ℕ)) heq
                  simp only [k'] at hval
                  rw [Function.update_self, Function.update_self] at hval
                  dsimp only at hval
                  ext; omega
                · have hval := congrArg (fun f : Idx => f i) heq
                  simpa only [k', Function.update_of_ne hi] using hval
              simp only [α, Pi.single_eq_of_ne hne, map_zero]
            · rw [gradedHAction_apply_zero M n j α l (by omega)]
      have hpow_eq : cTildePow k' w' = cTildePow k v := by
        simp only [cTildePow, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, w']
        rw [hmultiIter_update_succ cTilde hcTilde_comm (fun l => (k' l : ℕ)) j (deg k') v']
        rw [LinearEquiv.cast_cast]
        have hk_nat : (fun l : Fin r => (k l : ℕ)) =
            Function.update (fun l : Fin r => (k' l : ℕ)) j ((k' j : ℕ) + 1) := by
          funext l
          by_cases hl : l = j
          · subst l; simp only [k', Function.update_self]; omega
          · simp [k', Function.update_of_ne hl]
        rw [hmultiIter_congr cTilde hk_nat.symm (deg k' + 1) v', LinearEquiv.cast_cast]
        simp only [v']
        rw [hmultiIter_cast, LinearEquiv.cast_cast]
      have hih := ih k' hk'_sum w'
      rw [hpow_eq] at hih
      rw [hrel_val] at hrel_mem
      have hsub := Submodule.sub_mem K hih hrel_mem
      have hident :
          (Pi.single k' w' - gradedZeroIncl hm M n (cTildePow k v)) -
              (Pi.single k' w' - Pi.single k v) =
            Pi.single k v - gradedZeroIncl hm M n (cTildePow k v) := by
        abel
      rwa [hident] at hsub
  have hsurj : Function.Surjective ((Submodule.mkQ K).comp (gradedZeroIncl hm M n)) := by
    intro q
    obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective K q
    refine ⟨Ψ β, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    have hβ : β = ∑ k : Idx, Pi.single (M := fun a : Idx => M (deg a)) k (β k) := by
      funext k
      rw [hpiSum Finset.univ (fun a : Idx => Pi.single (M := fun b : Idx => M (deg b)) a (β a)) k,
        Finset.sum_eq_single k]
      · exact (Pi.single_eq_same (M := fun a : Idx => M (deg a)) k (β k)).symm
      · intro l _ hl
        exact Pi.single_eq_of_ne (M := fun a : Idx => M (deg a)) (Ne.symm hl) _
      · intro hmem; exact (hmem (Finset.mem_univ k)).elim
    have hΨβ : gradedZeroIncl hm M n (Ψ β) =
        ∑ k : Idx, gradedZeroIncl hm M n (cTildePow k (β k)) := by
      change gradedZeroIncl hm M n (∑ k : Idx, cTildePow k (β k)) = _
      exact map_sum _ _ _
    have hdiff : gradedZeroIncl hm M n (Ψ β) - β =
        - ∑ k : Idx, (Pi.single k (β k) - gradedZeroIncl hm M n (cTildePow k (β k))) := by
      rw [Finset.sum_sub_distrib, neg_sub, ← hβ, ← hΨβ]
    rw [hdiff]
    refine Submodule.neg_mem K (Submodule.sum_mem K fun k _ => ?_)
    exact hsingle_mem (∑ j : Fin r, (k j : ℕ)) k rfl (β k)
  exact ⟨hinj, hsurj⟩

/-- Corollary: any surjective `ℚ`-linear map out of the multi-indexed product whose kernel
equals the span of the relations `c_i - ∑_j A_{ij} H_j` restricts to a bijection on the
zero multi-index summand. -/
theorem gradedSurjection_bijective_of_invertible_matrix
    {r m : ℕ} (hm : 0 < m)
    (M : ℤ → Type*) [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)]
    (c : Fin r → ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1))
    (hc_comm : ∀ (i j : Fin r) (d : ℤ) (x : M d),
      c i (d - 1) (c j d x) = c j (d - 1) (c i d x))
    (A : Matrix (Fin r) (Fin r) ℚ) (hA : IsUnit A.det)
    (n : ℤ)
    (hvanish : ∀ d : ℤ, n - (r : ℤ) * (m : ℤ) + (m : ℤ) ≤ d → Subsingleton (M d))
    {Q : Type*} [AddCommGroup Q] [Module ℚ Q]
    (π : (∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ))) →ₗ[ℚ] Q)
    (hπ_surj : Function.Surjective π)
    (hπ_ker : LinearMap.ker π =
      ⨆ i : Fin r, LinearMap.range
        (gradedCAction M (c i) n - ∑ j : Fin r, A i j • gradedHAction M n j)) :
    Function.Bijective (π.comp (gradedZeroIncl hm M n)) := by
  set K := ⨆ i : Fin r, LinearMap.range
    (gradedCAction M (c i) n - ∑ j : Fin r, A i j • gradedHAction M n j)
  have hq := gradedQuotient_bijective_of_invertible_matrix hm M c hc_comm A hA n hvanish
  let e : (∀ k : Fin r → Fin m, M (n - (r : ℤ) * (m : ℤ) + ∑ l : Fin r, ((k l : ℕ) : ℤ))) ⧸ K →ₗ[ℚ] Q :=
    K.liftQ π (by rw [← hπ_ker])
  have he_bij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective K x
      have hβ : π β = 0 := hx
      have hmem : β ∈ K := by rwa [← hπ_ker]
      exact (Submodule.Quotient.mk_eq_zero K).mpr hmem
    · intro y
      obtain ⟨β, rfl⟩ := hπ_surj y
      exact ⟨Submodule.mkQ K β, rfl⟩
  have hcomp : (π.comp (gradedZeroIncl hm M n) : _ → Q) =
      e ∘ ((Submodule.mkQ K).comp (gradedZeroIncl hm M n)) := by
    ext x
    rfl
  rw [hcomp]
  exact he_bij.comp hq

end IteratedPuncturedAlgebra

end HodgeAtoms.Stack
