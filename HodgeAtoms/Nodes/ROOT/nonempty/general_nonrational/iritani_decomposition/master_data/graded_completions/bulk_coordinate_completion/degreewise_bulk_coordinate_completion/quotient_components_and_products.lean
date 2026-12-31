module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Tactic.NoncommRing

@[expose] public section

open scoped BigOperators DirectSum

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms

/-- Operations and their laws on the degreewise quotients of a filtered internal grading. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products.component_product_data"]
structure QuotientComponentProductData
    {P : Type u} [Ring P] [Algebra R P]
    (G : ℤ → Submodule R P)
    (K : ∀ w : ℤ, ∀ _n : ℕ, Submodule R (G w))
    (J : ℕ → Ideal P)
    (alg_mem : ∀ a : R, (algebraMap R P a) ∈ G 0)
    (hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)) where
  internal : DirectSum.IsInternal G
  one_mem : (1 : P) ∈ G 0
  kernel_iff : ∀ w n (x : G w), x ∈ K w n ↔ (x : P) ∈ J n
  descending : ∀ n, J (n + 1) ≤ J n
  twoSided : ∀ n, (J n).IsTwoSided
  homogeneous :
    letI : GradedAlgebra G :=
      { toDecomposition := internal.chooseDecomposition
        one_mem := one_mem
        mul_mem := fun {u v} _ _ hx hy => hmul u v ⟨_, hx⟩ ⟨_, hy⟩ }
    ∀ n, Ideal.IsHomogeneous G (J n)
  transition : ∀ w m n, n ≤ m →
    (G w ⧸ K w m) →ₗ[R] (G w ⧸ K w n)
  product : ∀ u v n,
    (G u ⧸ K u n) →ₗ[R] (G v ⧸ K v n) →ₗ[R] (G (u + v) ⧸ K (u + v) n)
  scalar : ∀ n, R →ₗ[R] (G 0 ⧸ K 0 n)
  transition_mk : ∀ w m n (hnm : n ≤ m) (x : G w),
    transition w m n hnm (Submodule.Quotient.mk x) = Submodule.Quotient.mk x
  product_mk : ∀ u v n (x : G u) (y : G v),
    product u v n (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨(x : P) * y, hmul u v x y⟩
  scalar_mk : ∀ n (a : R),
    scalar n a = Submodule.Quotient.mk ⟨algebraMap R P a, alg_mem a⟩
  product_assoc : ∀ u v w n (x : G u ⧸ K u n) (y : G v ⧸ K v n)
      (z : G w ⧸ K w n),
    cast (congrArg (fun d : ℤ => G d ⧸ K d n) (add_assoc u v w))
      (product (u + v) w n (product u v n x y) z) =
        product u (v + w) n x (product v w n y z)
  left_unit : ∀ w n (x : G w ⧸ K w n),
    cast (congrArg (fun d : ℤ => G d ⧸ K d n) (zero_add w))
      (product 0 w n (scalar n 1) x) = x
  right_unit : ∀ w n (x : G w ⧸ K w n),
    cast (congrArg (fun d : ℤ => G d ⧸ K d n) (add_zero w))
      (product w 0 n x (scalar n 1)) = x
  scalar_mul : ∀ n (a b : R),
    scalar n (a * b) = product 0 0 n (scalar n a) (scalar n b)
  scalar_central : ∀ w n (a : R) (x : G w ⧸ K w n),
    cast (congrArg (fun d : ℤ => G d ⧸ K d n) (zero_add w))
      (product 0 w n (scalar n a) x) =
    cast (congrArg (fun d : ℤ => G d ⧸ K d n) (add_zero w))
      (product w 0 n x (scalar n a))
  scalar_action_left : ∀ w n (a : R) (x : G w ⧸ K w n),
    cast (congrArg (fun d : ℤ => G d ⧸ K d n) (zero_add w))
      (product 0 w n (scalar n a) x) = a • x
  scalar_action_right : ∀ w n (a : R) (x : G w ⧸ K w n),
    cast (congrArg (fun d : ℤ => G d ⧸ K d n) (add_zero w))
      (product w 0 n x (scalar n a)) = a • x
  transition_product : ∀ u v m n (hnm : n ≤ m)
      (x : G u ⧸ K u m) (y : G v ⧸ K v m),
    transition (u + v) m n hnm (product u v m x y) =
      product u v n (transition u m n hnm x) (transition v m n hnm y)
  transition_scalar : ∀ m n (hnm : n ≤ m) (a : R),
    transition 0 m n hnm (scalar m a) = scalar n a
  transition_comp : ∀ w m l n (hlm : l ≤ m) (hnl : n ≤ l) (x : G w ⧸ K w m),
    transition w l n hnl (transition w m l hlm x) =
      transition w m n (hnl.trans hlm) x


end HodgeAtoms
