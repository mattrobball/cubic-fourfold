module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Tactic.NoncommRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products

@[expose] public section

open scoped BigOperators DirectSum

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms


/-- The quotient of each homogeneous piece inherits its product and scalar action from `P`.
The filtration ideals are required to be two-sided, so changing either representative preserves
the product even when `P` is noncommutative. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products"]
theorem quotient_components_and_products
    {P : Type u} [Ring P] [Algebra R P]
    (G : ℤ → Submodule R P)
    (hInternal : DirectSum.IsInternal G)
    (hone : (1 : P) ∈ G 0)
    (hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v))
    (J : ℕ → Ideal P)
    (descending : ∀ n, J (n + 1) ≤ J n)
    (twoSided : ∀ n, (J n).IsTwoSided)
    (homogeneous : ∀ n (x : P), x ∈ J n → ∀ w,
      (((DirectSum.component R ℤ (fun w => ↥(G w)) w) ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hInternal).symm x) : G w) : P) ∈ J n) :
    let K := fun w n => ((J n).restrictScalars R).comap (G w).subtype
    let alg_mem : ∀ a : R, (algebraMap R P a) ∈ G 0 := fun a => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (G 0).smul_mem a hone
    ∃ (transition : ∀ w m n, n ≤ m → (G w ⧸ K w m) →ₗ[R] (G w ⧸ K w n))
      (product : ∀ u v n, (G u ⧸ K u n) →ₗ[R] (G v ⧸ K v n) →ₗ[R] (G (u + v) ⧸ K (u + v) n))
      (scalar : ∀ n, R →ₗ[R] (G 0 ⧸ K 0 n)),
    (∀ w m n (hnm : n ≤ m) (x : G w), transition w m n hnm (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) ∧
    (∀ u v n (x : G u) (y : G v), product u v n (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = Submodule.Quotient.mk ⟨(x : P) * y, hmul u v x y⟩) ∧
    (∀ n (a : R), scalar n a = Submodule.Quotient.mk ⟨algebraMap R P a, alg_mem a⟩) ∧
    (∀ u v w n (x : G u ⧸ K u n) (y : G v ⧸ K v n) (z : G w ⧸ K w n), cast (congrArg (fun d : ℤ => G d ⧸ K d n) (add_assoc u v w)) (product (u + v) w n (product u v n x y) z) = product u (v + w) n x (product v w n y z)) ∧
    (∀ w n (x : G w ⧸ K w n), cast (congrArg (fun d : ℤ => G d ⧸ K d n) (zero_add w)) (product 0 w n (scalar n 1) x) = x) ∧
    (∀ w n (x : G w ⧸ K w n), cast (congrArg (fun d : ℤ => G d ⧸ K d n) (add_zero w)) (product w 0 n x (scalar n 1)) = x) ∧
    (∀ n (a b : R), scalar n (a * b) = product 0 0 n (scalar n a) (scalar n b)) ∧
    (∀ w n (a : R) (x : G w ⧸ K w n), cast (congrArg (fun d : ℤ => G d ⧸ K d n) (zero_add w)) (product 0 w n (scalar n a) x) = cast (congrArg (fun d : ℤ => G d ⧸ K d n) (add_zero w)) (product w 0 n x (scalar n a))) ∧
    (∀ w n (a : R) (x : G w ⧸ K w n), cast (congrArg (fun d : ℤ => G d ⧸ K d n) (zero_add w)) (product 0 w n (scalar n a) x) = a • x) ∧
    (∀ w n (a : R) (x : G w ⧸ K w n), cast (congrArg (fun d : ℤ => G d ⧸ K d n) (add_zero w)) (product w 0 n x (scalar n a)) = a • x) ∧
    (∀ u v m n (hnm : n ≤ m) (x : G u ⧸ K u m) (y : G v ⧸ K v m), transition (u + v) m n hnm (product u v m x y) = product u v n (transition u m n hnm x) (transition v m n hnm y)) ∧
    (∀ m n (hnm : n ≤ m) (a : R), transition 0 m n hnm (scalar m a) = scalar n a) ∧
    (∀ w m l n (hlm : l ≤ m) (hnl : n ≤ l) (x : G w ⧸ K w m), transition w l n hnl (transition w m l hlm x) = transition w m n (hnl.trans hlm) x) ∧
    (∀ w m n (h : n ≤ m), transition w m n h 0 = 0) ∧
    (∀ w m n (h : n ≤ m) (x y : G w ⧸ K w m), transition w m n h (x + y) = transition w m n h x + transition w m n h y) ∧
    (∀ w m n (h : n ≤ m) (a : R) (x : G w ⧸ K w m), transition w m n h (a • x) = a • transition w m n h x) ∧
    (∀ u v n (y : G v ⧸ K v n), product u v n 0 y = 0) ∧
    (∀ u v n (x : G u ⧸ K u n), product u v n x 0 = 0) ∧
    (∀ u v n (x₁ x₂ : G u ⧸ K u n) (y : G v ⧸ K v n), product u v n (x₁ + x₂) y = product u v n x₁ y + product u v n x₂ y) ∧
    (∀ u v n (x : G u ⧸ K u n) (y₁ y₂ : G v ⧸ K v n), product u v n x (y₁ + y₂) = product u v n x y₁ + product u v n x y₂) ∧
    (∀ u v n (a : R) (x : G u ⧸ K u n) (y : G v ⧸ K v n), product u v n (a • x) y = a • product u v n x y) ∧
    (∀ u v n (a : R) (x : G u ⧸ K u n) (y : G v ⧸ K v n), product u v n x (a • y) = a • product u v n x y) ∧
    (∀ n, scalar n 0 = 0) ∧
    (∀ n (a b : R), scalar n (a + b) = scalar n a + scalar n b) ∧
    (∀ n (a b : R), scalar n (a • b) = a • scalar n b) ∧
    (∀ w n (h : n ≤ n) (x : G w ⧸ K w n), transition w n n h x = x) ∧
    (∀ u v n (x x' : G u) (y y' : G v), (Submodule.Quotient.mk x : G u ⧸ K u n) = Submodule.Quotient.mk x' → (Submodule.Quotient.mk y : G v ⧸ K v n) = Submodule.Quotient.mk y' → product u v n (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = product u v n (Submodule.Quotient.mk x') (Submodule.Quotient.mk y')) ∧
    (∀ n (a : R), scalar n a = Submodule.Quotient.mk (a • (⟨1, hone⟩ : G 0))) ∧
    (∀ w m n (h : n ≤ m) (x x' : G w), (Submodule.Quotient.mk x : G w ⧸ K w m) = Submodule.Quotient.mk x' → transition w m n h (Submodule.Quotient.mk x) = transition w m n h (Submodule.Quotient.mk x')) ∧
    (∀ w n (x y : G w), (Submodule.Quotient.mk x : G w ⧸ K w n) = Submodule.Quotient.mk y ↔ ((x : P) - y) ∈ J n) := by
  let K : ∀ w : ℤ, ∀ n : ℕ, Submodule R (G w) :=
    fun w n => ((J n).restrictScalars R).comap (G w).subtype
  have hK : ∀ w n (x : G w), x ∈ K w n ↔ (x : P) ∈ J n :=
    fun _ _ _ => Iff.rfl
  have alg_mem : ∀ a : R, (algebraMap R P a) ∈ G 0 := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one]
    exact (G 0).smul_mem a hone
  have hJ : ∀ m n, n ≤ m → J m ≤ J n := by
    intro m n hnm
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (descending k).trans ih
  let t : ∀ w m n, n ≤ m →
      (G w ⧸ K w m) →ₗ[R] (G w ⧸ K w n) := fun w m n hnm =>
    (K w m).mapQ (K w n) (LinearMap.id : G w →ₗ[R] G w) (by
      intro x hx
      exact (hK w n x).2 (hJ m n hnm ((hK w m x).1 hx)))
  let algLin : R →ₗ[R] G 0 :=
    LinearMap.codRestrict (G 0) (Algebra.linearMap R P) (by
      intro a
      exact (fun h => h) ((by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (G 0).smul_mem a hone) : (algebraMap R P a) ∈ G 0))
  let c : ∀ n, R →ₗ[R] (G 0 ⧸ K 0 n) := fun n => (K 0 n).mkQ.comp algLin
  let m : ∀ u v n,
      (G u ⧸ K u n) → (G v ⧸ K v n) → (G (u + v) ⧸ K (u + v) n) :=
    fun u v n x y => Quotient.liftOn₂ x y
      (fun a b => Submodule.Quotient.mk ⟨(a : P) * b, hmul u v a b⟩)
      (by
        intro a b a' b' hab hbb
        let : (J n).IsTwoSided := twoSided n
        have haJ : ((a - a' : G u) : P) ∈ J n :=
          (hK u n (a - a')).1 ((K u n).quotientRel_def.1 hab)
        have hbJ : ((b - b' : G v) : P) ∈ J n :=
          (hK v n (b - b')).1 ((K v n).quotientRel_def.1 hbb)
        have hsum : (((a : P) - a') * b + (a' : P) * ((b : P) - b')) ∈ J n := by
          exact (J n).add_mem
            ((J n).mul_mem_right (b : P) haJ)
            ((J n).mul_mem_left (a' : P) hbJ)
        have hprodJ : (a * b - a' * b' : P) ∈ J n := by
          have hfactor : (a : P) * b - (a' : P) * b' =
              ((a : P) - a') * b + (a' : P) * ((b : P) - b') := by noncomm_ring
          rw [hfactor]
          exact hsum
        apply Quotient.sound
        apply (K (u + v) n).quotientRel_def.2
        apply (hK (u + v) n _).2
        change (a : P) * b - (a' : P) * b' ∈ J n
        exact hprodJ)
  have hm_mk : ∀ u v n (x : G u) (y : G v), m u v n (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = Submodule.Quotient.mk ⟨(x : P) * y, hmul u v x y⟩ := by
    intro u v n x y
    rfl
  have hc_mk : ∀ n (a : R), c n a = Submodule.Quotient.mk ⟨algebraMap R P a, alg_mem a⟩ := by
    intro n a
    rfl
  have ht_mk : ∀ w m n (hnm : n ≤ m) (x : G w), t w m n hnm (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
    intro w m n hnm x
    simp [t]
  have hadd_left : ∀ u v n (x₁ x₂ : G u ⧸ K u n) (y : G v ⧸ K v n), m u v n (x₁ + x₂) y = m u v n x₁ y + m u v n x₂ y := by
    intro u v n x₁ x₂ y
    refine Submodule.Quotient.induction_on _ x₁ ?_
    intro x₁
    refine Submodule.Quotient.induction_on _ x₂ ?_
    intro x₂
    refine Submodule.Quotient.induction_on _ y ?_
    intro y
    simp only [← Submodule.Quotient.mk_add, hm_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact add_mul (x₁ : P) (x₂ : P) (y : P)
  have hadd_right : ∀ u v n (x : G u ⧸ K u n) (y₁ y₂ : G v ⧸ K v n), m u v n x (y₁ + y₂) = m u v n x y₁ + m u v n x y₂ := by
    intro u v n x y₁ y₂
    refine Submodule.Quotient.induction_on _ x ?_
    intro x
    refine Submodule.Quotient.induction_on _ y₁ ?_
    intro y₁
    refine Submodule.Quotient.induction_on _ y₂ ?_
    intro y₂
    simp only [← Submodule.Quotient.mk_add, hm_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact mul_add (x : P) (y₁ : P) (y₂ : P)
  have hsmul_left : ∀ u v n (a : R) (x : G u ⧸ K u n) (y : G v ⧸ K v n), m u v n (a • x) y = a • m u v n x y := by
    intro u v n a x y
    refine Submodule.Quotient.induction_on _ x ?_
    intro x
    refine Submodule.Quotient.induction_on _ y ?_
    intro y
    simp only [← Submodule.Quotient.mk_smul, hm_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact smul_mul_assoc a (x : P) (y : P)
  have hsmul_right : ∀ u v n (a : R) (x : G u ⧸ K u n) (y : G v ⧸ K v n), m u v n x (a • y) = a • m u v n x y := by
    intro u v n a x y
    refine Submodule.Quotient.induction_on _ x ?_
    intro x
    refine Submodule.Quotient.induction_on _ y ?_
    intro y
    simp only [← Submodule.Quotient.mk_smul, hm_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact mul_smul_comm a (x : P) (y : P)
  let mLin : ∀ u v n,
      (G u ⧸ K u n) →ₗ[R] (G v ⧸ K v n) →ₗ[R] (G (u + v) ⧸ K (u + v) n) :=
    fun u v n => LinearMap.mk₂ R (m u v n)
      (hadd_left u v n) (hsmul_left u v n) (hadd_right u v n) (hsmul_right u v n)
  have hmLin_mk : ∀ u v n (x : G u) (y : G v), mLin u v n (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = Submodule.Quotient.mk ⟨(x : P) * y, hmul u v x y⟩ := by
    intro u v n x y
    exact hm_mk u v n x y
  have cast_mk : ∀ {i j : ℤ} (h : i = j) (n : ℕ) (x : G i), cast (congrArg (fun d : ℤ => G d ⧸ K d n) h) (Submodule.Quotient.mk x) = Submodule.Quotient.mk (cast (congrArg (fun d : ℤ => ↥(G d)) h) x) := by
    intro i j h n x
    cases h
    rfl
  have cast_val : ∀ {i j : ℤ} (h : i = j) (x : G i), ((cast (congrArg (fun d : ℤ => ↥(G d)) h) x : G j) : P) = (x : P) := by
    intro i j h x
    cases h
    rfl
  have D : QuotientComponentProductData G K J alg_mem hmul := by
    refine {
      internal := hInternal
      one_mem := hone
      kernel_iff := hK
      descending := descending
      twoSided := twoSided
      homogeneous := by
        let : GradedAlgebra G :=
          { toDecomposition := hInternal.chooseDecomposition
            one_mem := hone
            mul_mem := fun {u v} _ _ hx hy => hmul u v ⟨_, hx⟩ ⟨_, hy⟩ }
        intro n
        rw [Ideal.isHomogeneous_iff_forall_subset]
        intro w x hx
        have hdecomp : DirectSum.decompose G x =
            (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hInternal).symm x := by
          apply hInternal.injective
          exact ((DirectSum.decompose G).symm_apply_apply x).trans
            ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hInternal).apply_symm_apply x).symm
        simpa [hdecomp] using (by exact homogeneous n x hx w :
          (((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hInternal).symm x w : G w) : P) ∈ J n)
      transition := t
      product := mLin
      scalar := c
      transition_mk := ?_
      product_mk := ?_
      scalar_mk := ?_
      product_assoc := ?_
      left_unit := ?_
      right_unit := ?_
      scalar_mul := ?_
      scalar_central := ?_
      scalar_action_left := ?_
      scalar_action_right := ?_
      transition_product := ?_
      transition_scalar := ?_
      transition_comp := ?_ }
    · intro w m n hnm x
      simp [t]
    · intro u v n x y
      rfl
    · intro n a
      rfl
    · intro u v w n x y z
      change cast (congrArg (fun d : ℤ => G d ⧸ K d n) (add_assoc u v w))
        (m (u + v) w n (m u v n x y) z) = m u (v + w) n x (m v w n y z)
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      refine Submodule.Quotient.induction_on _ y ?_
      intro y
      refine Submodule.Quotient.induction_on _ z ?_
      intro z
      simp only [hm_mk]
      rw [cast_mk (add_assoc u v w) n]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      exact (cast_val (add_assoc u v w)
        ⟨(x : P) * y * z, hmul (u + v) w ⟨(x : P) * y, hmul u v x y⟩ z⟩).trans
          (mul_assoc (x : P) (y : P) (z : P))
    · intro w n x
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      simp only [hc_mk, hmLin_mk]
      rw [cast_mk (zero_add w) n]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      exact (cast_val (zero_add w)
        ⟨algebraMap R P 1 * x, hmul 0 w ⟨algebraMap R P 1, alg_mem 1⟩ x⟩).trans (by simp)
    · intro w n x
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      simp only [hc_mk, hmLin_mk]
      rw [cast_mk (add_zero w) n]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      exact (cast_val (add_zero w)
        ⟨(x : P) * algebraMap R P 1, hmul w 0 x ⟨algebraMap R P 1, alg_mem 1⟩⟩).trans (by simp)
    · intro n a b
      simp only [hc_mk, hmLin_mk]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      simp
    · intro w n a x
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      simp only [hc_mk, hmLin_mk]
      rw [cast_mk (zero_add w) n, cast_mk (add_zero w) n]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      exact ((cast_val (zero_add w)
        ⟨algebraMap R P a * x, hmul 0 w ⟨algebraMap R P a, alg_mem a⟩ x⟩).trans
          (Algebra.commutes a (x : P))).trans
            (cast_val (add_zero w)
              ⟨(x : P) * algebraMap R P a, hmul w 0 x ⟨algebraMap R P a, alg_mem a⟩⟩).symm
    · intro w n a x
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      simp only [hc_mk, hmLin_mk, ← Submodule.Quotient.mk_smul]
      rw [cast_mk (zero_add w) n]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      exact (cast_val (zero_add w)
        ⟨algebraMap R P a * x, hmul 0 w ⟨algebraMap R P a, alg_mem a⟩ x⟩).trans (by
          simp [Algebra.smul_def])
    · intro w n a x
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      simp only [hc_mk, hmLin_mk]
      rw [cast_mk (add_zero w) n]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      simpa [Algebra.smul_def] using
        (cast_val (add_zero w)
          ⟨(x : P) * algebraMap R P a, hmul w 0 x ⟨algebraMap R P a, alg_mem a⟩⟩).trans
            (Algebra.commutes a (x : P)).symm
    · intro u v m n hmn x y
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      refine Submodule.Quotient.induction_on _ y ?_
      intro y
      simp only [hmLin_mk, ht_mk]
    · intro m n hmn a
      rw [hc_mk m a, ht_mk 0 m n hmn, hc_mk n a]
    · intro w m l n hlm hnl x
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      simp [t]
  refine ⟨D.transition, D.product, D.scalar, D.transition_mk, D.product_mk, D.scalar_mk, D.product_assoc, D.left_unit, D.right_unit, D.scalar_mul, D.scalar_central, D.scalar_action_left, D.scalar_action_right, D.transition_product, D.transition_scalar, D.transition_comp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; exact map_zero _
  · intros; exact map_add _ _ _
  · intros; exact map_smul _ _ _
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; exact map_zero _
  · intros; exact map_add _ _ _
  · intros; exact map_smul _ _ _
  ·
      intro w n h x
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      exact D.transition_mk w n n h x
  · intros u v n x x' y y' hx hy; rw [hx, hy]
  · intro n a
    rw [D.scalar_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact Algebra.algebraMap_eq_smul_one a
  · intro w m n h x x' hx
    rw [hx]
  · intro w n x y
    constructor
    · intro h
      exact (hK w n (x - y)).1 ((K w n).quotientRel_def.1 (Quotient.exact h))
    · intro h
      exact Quotient.sound ((K w n).quotientRel_def.2 ((hK w n (x - y)).2 h))

end HodgeAtoms
