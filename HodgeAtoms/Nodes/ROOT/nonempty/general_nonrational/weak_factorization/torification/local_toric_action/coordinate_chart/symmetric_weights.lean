module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Let `A` be a `K`-algebra graded by `ℤ` and `x : A → K` a point. There is a point `y` with the
same values on elements of degree zero, such that the degrees of the homogeneous elements which do
not vanish at `y` are closed under negation. If the degrees for `x` are not closed under negation,
they all have the same sign, and `y` is the value of `x` on the degree-zero part. -/
theorem exists_algHom_symmetric_weights {K A A₀ : Type*} [Field K] [CommRing A] [Algebra K A]
    [CommRing A₀] [Algebra A₀ A] (𝒜 : ℤ → Submodule A₀ A) [GradedRing 𝒜]
    (hK : ∀ k : K, algebraMap K A k ∈ 𝒜 0) (x : A →ₐ[K] K) :
    ∃ y : A →ₐ[K] K, (∀ a ∈ 𝒜 0, y a = x a) ∧
      ∀ d, ∀ a ∈ 𝒜 d, y a ≠ 0 → ∃ b ∈ 𝒜 (-d), y b ≠ 0 := by
  classical
  by_cases hx : ∀ d, ∀ a ∈ 𝒜 d, x a ≠ 0 → ∃ b ∈ 𝒜 (-d), x b ≠ 0
  · exact ⟨x, fun _ _ => rfl, hx⟩
  let D : AddSubmonoid ℤ :=
    { carrier := {d | ∃ a ∈ 𝒜 d, x a ≠ 0}
      add_mem' := by
        rintro d e ⟨a, ha, hxa⟩ ⟨b, hb, hxb⟩
        exact ⟨a * b, SetLike.mul_mem_graded ha hb, by
          rw [map_mul]
          exact mul_ne_zero hxa hxb⟩
      zero_mem' := ⟨1, SetLike.GradedOne.one_mem, by
        rw [map_one]
        exact one_ne_zero⟩ }
  obtain ⟨d, hd, hd'⟩ : ∃ d ∈ D, -d ∉ D := by
    push Not at hx
    obtain ⟨d, a, ha, hxa, h⟩ := hx
    exact ⟨d, ⟨a, ha, hxa⟩, fun ⟨b, hb, hxb⟩ => hxb (h b hb)⟩
  -- No nonzero degree lies in `D` together with its negative.
  have hsame : ∀ e ∈ D, 0 ≤ e * d := by
    intro e he
    by_contra hneg
    rw [not_le] at hneg
    apply hd'
    rcases lt_trichotomy d 0 with h | h | h
    · have he0 : 0 < e := by nlinarith
      have h1 : -d = (e - 1).toNat • d + d.natAbs • e := by
        rw [nsmul_eq_mul, nsmul_eq_mul, Int.toNat_of_nonneg (by lia), Int.natCast_natAbs,
          abs_of_neg h]
        ring
      rw [h1]
      exact add_mem (nsmul_mem hd _) (nsmul_mem he _)
    · rw [h, neg_zero]
      exact zero_mem D
    · have he0 : e < 0 := by nlinarith
      have h1 : -d = (-e - 1).toNat • d + d.natAbs • e := by
        rw [nsmul_eq_mul, nsmul_eq_mul, Int.toNat_of_nonneg (by lia), Int.natCast_natAbs,
          abs_of_pos h]
        ring
      rw [h1]
      exact add_mem (nsmul_mem hd _) (nsmul_mem he _)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd' (by rw [neg_zero]; exact zero_mem D)
  have hzero : ∀ i, i ≠ 0 → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 (-i), x (a * b) = 0 := by
    intro i hi a ha b hb
    by_contra h
    rw [map_mul] at h
    have h1 := hsame i ⟨a, ha, left_ne_zero_of_mul h⟩
    have h2 := hsame (-i) ⟨b, hb, right_ne_zero_of_mul h⟩
    have h3 : i * d = 0 := by lia
    exact (mul_ne_zero hi hd0) h3
  let f : A →+ K :=
    { toFun := fun a => x (DirectSum.decompose 𝒜 a 0)
      map_zero' := by simp
      map_add' := fun a b => by
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add] }
  have hf : ∀ a, f a = x (DirectSum.decompose 𝒜 a 0) := fun a => rfl
  have hf0 : ∀ a ∈ 𝒜 0, f a = x a := fun a ha => by
    rw [hf, DirectSum.decompose_of_mem_same 𝒜 ha]
  have hfne : ∀ i, i ≠ 0 → ∀ a ∈ 𝒜 i, f a = 0 := fun i hi a ha => by
    rw [hf, DirectSum.decompose_of_mem_ne 𝒜 ha hi, map_zero]
  have hmul : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ a
    · rw [zero_mul, map_zero, zero_mul]
    · intro i a
      refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ b
      · rw [mul_zero, map_zero, mul_zero]
      · intro j b
        have hab : (a : A) * b ∈ 𝒜 (i + j) := SetLike.mul_mem_graded a.2 b.2
        by_cases hi : i = 0
        · subst hi
          by_cases hj : j = 0
          · subst hj
            rw [hf0 _ a.2, hf0 _ b.2, hf0 _ (by simpa using hab), map_mul]
          · rw [hfne j hj _ b.2, mul_zero, hfne _ (by simpa using hj) _ hab]
        · rw [hfne i hi _ a.2, zero_mul]
          by_cases hij : i + j = 0
          · obtain rfl : j = -i := by lia
            rw [hf0 _ (by simpa using hab)]
            exact hzero i hi a a.2 b b.2
          · exact hfne _ hij _ hab
      · intro b b' h h'
        rw [mul_add, map_add, h, h', map_add, mul_add]
    · intro a a' h h'
      rw [add_mul, map_add, h, h', map_add, add_mul]
  let y : A →ₐ[K] K :=
    { toFun := f
      map_one' := by rw [hf0 _ SetLike.GradedOne.one_mem, map_one]
      map_mul' := hmul
      map_zero' := map_zero f
      map_add' := map_add f
      commutes' := fun k => by rw [hf0 _ (hK k), AlgHom.commutes] }
  refine ⟨y, hf0, fun d a ha hya => ?_⟩
  obtain rfl : d = 0 := by
    by_contra hd
    exact hya (hfne d hd a ha)
  exact ⟨1, by rw [neg_zero]; exact SetLike.GradedOne.one_mem, by
    rw [map_one]
    exact one_ne_zero⟩

end HodgeAtoms
