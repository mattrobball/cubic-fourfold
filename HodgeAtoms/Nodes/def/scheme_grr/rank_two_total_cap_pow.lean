module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The degree `p` cap operator is additive over finite sums of classes. -/
theorem totalCap_sum {ι : Type*} (p : ℕ) (s : Finset ι)
    (f : ι → rationalTotalChowClass C sX) :
    totalCap C sX p (∑ i ∈ s, f i) = ∑ i ∈ s, totalCap C sX p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; rw [totalCap_eq, map_zero, map_zero]
  | insert _ _ ha ih => rw [Finset.sum_insert ha, totalCap_add C sX p, ih, Finset.sum_insert ha]

/-- The degree `p` cap operator of a scalar multiple of a power of a degree one class
is the scalar multiple of the `p`-th power of the degree one cap operator. -/
theorem totalCap_tmul_pow (x : TotalChowClass C sX) (hx : x.IsHomogeneous 1) (q : ℚ) :
    ∀ p : ℕ, totalCap C sX p (q ⊗ₜ[ℤ] (x ^ p)) =
      q • (totalCap C sX 1 (1 ⊗ₜ[ℤ] x)) ^ p := by
  have happ : ∀ (p : ℕ) (c : TotalChowClass C sX),
      TotalChowClass.componentAddHom C sX p c = c p := fun p c => rfl
  intro p
  induction p with
  | zero =>
    calc totalCap C sX 0 (q ⊗ₜ[ℤ] (x ^ 0))
        = rationalChowCap C (gysinSystemOfInvertible C) sX ((0 : ℕ) : ℤ)
            (q ⊗ₜ[ℤ] (1 : TotalChowClass C sX) 0) := by
          rw [pow_zero, totalCap_tmul, happ]
      _ = q • rationalChowCap C (gysinSystemOfInvertible C) sX ((0 : ℕ) : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] (1 : TotalChowClass C sX) 0) := by
          have hq : q ⊗ₜ[ℤ] (1 : TotalChowClass C sX) 0 =
              q • ((1 : ℚ) ⊗ₜ[ℤ] (1 : TotalChowClass C sX) 0) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hq, map_smul]
      _ = q • 1 := by rw [Stacks.WeilDeRham.rationalChowCap_one_zero]
      _ = q • (totalCap C sX 1 (1 ⊗ₜ[ℤ] x)) ^ 0 := by rw [pow_zero]
  | succ p ih =>
    have hvan : ∀ j ∈ Finset.range (p + 1 + 1), j ≠ 1 →
        rationalChowCap C (gysinSystemOfInvertible C) sX ((p + 1 - j : ℕ) : ℤ)
            (q ⊗ₜ[ℤ] (x ^ p) (p + 1 - j)) *
          rationalChowCap C (gysinSystemOfInvertible C) sX (j : ℤ) (1 ⊗ₜ[ℤ] x j) = 0 := by
      intro j _ hj1
      rw [hx j hj1, TensorProduct.tmul_zero, map_zero, mul_zero]
    have hmem : (1 : ℕ) ∈ Finset.range (p + 1 + 1) := Finset.mem_range.mpr (by omega)
    calc totalCap C sX (p + 1) (q ⊗ₜ[ℤ] (x ^ (p + 1)))
        = rationalChowCap C (gysinSystemOfInvertible C) sX ((p + 1 : ℕ) : ℤ)
            ((q * 1) ⊗ₜ[ℤ] (x ^ p * x) (p + 1)) := by
          rw [pow_succ, totalCap_tmul, happ, mul_one]
      _ = ∑ j ∈ Finset.range (p + 1 + 1),
            rationalChowCap C (gysinSystemOfInvertible C) sX ((p + 1 - j : ℕ) : ℤ)
                (q ⊗ₜ[ℤ] (x ^ p) (p + 1 - j)) *
              rationalChowCap C (gysinSystemOfInvertible C) sX (j : ℤ) (1 ⊗ₜ[ℤ] x j) :=
          rationalChowCap_tmul_mul_apply C sX (x ^ p) x q 1 (p + 1)
      _ = rationalChowCap C (gysinSystemOfInvertible C) sX ((p + 1 - 1 : ℕ) : ℤ)
              (q ⊗ₜ[ℤ] (x ^ p) (p + 1 - 1)) *
            rationalChowCap C (gysinSystemOfInvertible C) sX (1 : ℤ) (1 ⊗ₜ[ℤ] x 1) :=
          Finset.sum_eq_single 1 hvan (fun h => absurd hmem h)
      _ = q • (totalCap C sX 1 (1 ⊗ₜ[ℤ] x)) ^ (p + 1) := by
          have e1 : p + 1 - 1 = p := Nat.add_sub_cancel p 1
          rw [e1, ← happ p (x ^ p), ← totalCap_tmul, ih, ← happ 1 x]
          show q • (totalCap C sX 1 (1 ⊗ₜ[ℤ] x)) ^ p *
              rationalChowCap C (gysinSystemOfInvertible C) sX ((1 : ℕ) : ℤ)
                ((1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX 1 x) =
            q • (totalCap C sX 1 (1 ⊗ₜ[ℤ] x)) ^ (p + 1)
          rw [← totalCap_tmul, pow_succ, smul_mul_assoc]

/-- The cap operator of a scalar multiple of a product of powers of two degree one
classes is the scalar multiple of the product of the powers of the cap operators. -/
theorem totalCap_tmul_pow_mul (x y : TotalChowClass C sX) (hx : x.IsHomogeneous 1)
    (hy : y.IsHomogeneous 1) (q : ℚ) (p1 p2 : ℕ) :
    totalCap C sX (p1 + p2) (q ⊗ₜ[ℤ] ((x ^ p1) * (y ^ p2))) =
      q • ((totalCap C sX 1 (1 ⊗ₜ[ℤ] x)) ^ p1 * (totalCap C sX 1 (1 ⊗ₜ[ℤ] y)) ^ p2) := by
  have happ : ∀ (p : ℕ) (c : TotalChowClass C sX),
      TotalChowClass.componentAddHom C sX p c = c p := fun p c => rfl
  have hvan : ∀ j ∈ Finset.range (p1 + p2 + 1), j ≠ p2 →
      rationalChowCap C (gysinSystemOfInvertible C) sX ((p1 + p2 - j : ℕ) : ℤ)
          (q ⊗ₜ[ℤ] (x ^ p1) (p1 + p2 - j)) *
        rationalChowCap C (gysinSystemOfInvertible C) sX (j : ℤ) (1 ⊗ₜ[ℤ] (y ^ p2) j) = 0 := by
    intro j _ hj
    rw [(hy.pow p2) j hj, TensorProduct.tmul_zero, map_zero, mul_zero]
  have hmem : p2 ∈ Finset.range (p1 + p2 + 1) := Finset.mem_range.mpr (by omega)
  calc totalCap C sX (p1 + p2) (q ⊗ₜ[ℤ] ((x ^ p1) * (y ^ p2)))
      = rationalChowCap C (gysinSystemOfInvertible C) sX ((p1 + p2 : ℕ) : ℤ)
          ((q * 1) ⊗ₜ[ℤ] ((x ^ p1) * (y ^ p2)) (p1 + p2)) := by
        rw [totalCap_tmul, happ, mul_one]
    _ = ∑ j ∈ Finset.range (p1 + p2 + 1),
          rationalChowCap C (gysinSystemOfInvertible C) sX ((p1 + p2 - j : ℕ) : ℤ)
              (q ⊗ₜ[ℤ] (x ^ p1) (p1 + p2 - j)) *
            rationalChowCap C (gysinSystemOfInvertible C) sX (j : ℤ) (1 ⊗ₜ[ℤ] (y ^ p2) j) :=
        rationalChowCap_tmul_mul_apply C sX (x ^ p1) (y ^ p2) q 1 (p1 + p2)
    _ = rationalChowCap C (gysinSystemOfInvertible C) sX ((p1 + p2 - p2 : ℕ) : ℤ)
            (q ⊗ₜ[ℤ] (x ^ p1) (p1 + p2 - p2)) *
          rationalChowCap C (gysinSystemOfInvertible C) sX (p2 : ℤ) (1 ⊗ₜ[ℤ] (y ^ p2) p2) :=
        Finset.sum_eq_single p2 hvan (fun h => absurd hmem h)
    _ = q • ((totalCap C sX 1 (1 ⊗ₜ[ℤ] x)) ^ p1 * (totalCap C sX 1 (1 ⊗ₜ[ℤ] y)) ^ p2) := by
        have e : p1 + p2 - p2 = p1 := by omega
        rw [e, ← happ p1 (x ^ p1), ← totalCap_tmul, totalCap_tmul_pow C sX x hx q p1,
          ← happ p2 (y ^ p2), ← totalCap_tmul, totalCap_tmul_pow C sX y hy 1 p2, one_smul,
          smul_mul_assoc]

end HodgeAtoms.SchemeGRR
