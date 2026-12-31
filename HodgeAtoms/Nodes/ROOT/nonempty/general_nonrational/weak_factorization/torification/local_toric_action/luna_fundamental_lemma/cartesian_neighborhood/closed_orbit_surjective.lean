module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

universe u v w

/-- A submonoid of `ℤ` containing `d` and both `i` and `-i` for some `i ≠ 0` contains `-d`. -/
private theorem neg_mem_of_mem_neg_mem (S : AddSubmonoid ℤ) {d i : ℤ} (hd : d ∈ S) (hi : i ∈ S)
    (hi' : -i ∈ S) (h0 : i ≠ 0) : -d ∈ S := by
  have key : ∀ k : ℤ, 0 < k → k ∈ S → -k ∈ S → -d ∈ S := by
    intro k hk h1 h2
    rcases le_total 0 d with h | h
    · have h3 : -d = d.toNat • (-k) + (k - 1).toNat • d := by
        rw [nsmul_eq_mul, nsmul_eq_mul, Int.natCast_toNat_eq_self.mpr h,
          Int.natCast_toNat_eq_self.mpr (by omega)]
        ring
      rw [h3]
      exact add_mem (S.nsmul_mem h2 _) (S.nsmul_mem hd _)
    · have h3 : -d = (-d).toNat • k + (k - 1).toNat • d := by
        rw [nsmul_eq_mul, nsmul_eq_mul, Int.natCast_toNat_eq_self.mpr (by omega),
          Int.natCast_toNat_eq_self.mpr (by omega)]
        ring
      rw [h3]
      exact add_mem (S.nsmul_mem h1 _) (S.nsmul_mem hd _)
  rcases lt_or_gt_of_ne h0 with h | h
  · exact key (-i) (by omega) hi' (by rwa [neg_neg])
  · exact key i h hi hi'

/-- In an algebraically closed field of characteristic zero there is, for each `n`, a unit whose
powers equal to one are exactly the multiples of `n`. -/
private theorem exists_unit_zpow_eq_one_iff (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (n : ℤ) : ∃ t : Kˣ, ∀ d : ℤ, t ^ d = 1 ↔ n ∣ d := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨Units.mk0 2 two_ne_zero, fun d => ?_⟩
    rw [zero_dvd_iff]
    constructor
    · intro h
      have h1 : ((2 : ℚ) ^ d : K) = 1 := by
        have h5 := congrArg Units.val h
        simpa using h5
      have h2 : (2 : ℚ) ^ d = (2 : ℚ) ^ (0 : ℤ) := by
        rw [zpow_zero]
        exact_mod_cast h1
      exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) h2
    · rintro rfl
      exact zpow_zero _
  · have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
    have : NeZero (n.natAbs : K) := ⟨Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n.natAbs
    obtain ⟨t, rfl⟩ := hζ.isUnit (Int.natAbs_ne_zero.mpr hn)
    refine ⟨t, fun d => ?_⟩
    have ht : IsPrimitiveRoot t n.natAbs := IsPrimitiveRoot.coe_units_iff.mp hζ
    rw [ht.zpow_eq_one_iff_dvd, Int.natAbs_dvd]

/-- Let `x` be a `K`-point of a graded algebra whose `𝔾ₘ`-orbit is closed: every point `y` where
all functions vanish which vanish on the orbit is a translate of `x`. Then the degrees of the
homogeneous functions not vanishing at `x` form a group. -/
private theorem neg_mem_degrees_of_closed_orbit {K : Type u} [Field K]
    {A : Type v} [CommRing A] [Algebra K A] {A₀ : Type w} [CommRing A₀] [Algebra A₀ A]
    (𝒜 : ℤ → Submodule A₀ A) [GradedRing 𝒜] (hK : ∀ c : K, algebraMap K A c ∈ 𝒜 0)
    (x : A →ₐ[K] K)
    (hclosed : ∀ y : A →ₐ[K] K,
      (∀ a, (∀ d, x (DirectSum.decompose 𝒜 a d) = 0) → y a = 0) →
        ∃ t : Kˣ, ∀ d, ∀ a ∈ 𝒜 d, y a = ((t ^ d : Kˣ) : K) * x a)
    (S : AddSubmonoid ℤ) (hS : ∀ d, d ∈ S ↔ ∃ a ∈ 𝒜 d, x a ≠ 0) {d : ℤ} (hd : d ∈ S) :
    -d ∈ S := by
  classical
  by_contra hnd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hnd (by rwa [neg_zero])
  have hzero : ∀ i a b, i ≠ 0 → a ∈ 𝒜 i → b ∈ 𝒜 (-i) → x a * x b = 0 := by
    intro i a b hi ha hb
    by_contra h
    exact hnd (neg_mem_of_mem_neg_mem S hd ((hS i).mpr ⟨a, ha, left_ne_zero_of_mul h⟩)
      ((hS (-i)).mpr ⟨b, hb, right_ne_zero_of_mul h⟩) hi)
  have hof : ∀ i a, a ∈ 𝒜 i → x (DirectSum.decompose 𝒜 a 0) = if i = 0 then x a else 0 := by
    intro i a ha
    split_ifs with h
    · subst h
      rw [DirectSum.decompose_of_mem_same 𝒜 ha]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 ha h, map_zero]
  have hadd : ∀ a b, x (DirectSum.decompose 𝒜 (a + b) 0) =
      x (DirectSum.decompose 𝒜 a 0) + x (DirectSum.decompose 𝒜 b 0) := by
    intro a b
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]
  have hmul : ∀ a b, x (DirectSum.decompose 𝒜 (a * b) 0) =
      x (DirectSum.decompose 𝒜 a 0) * x (DirectSum.decompose 𝒜 b 0) := by
    intro a b
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a a' ha ha' => rw [add_mul, hadd, hadd, ha, ha', add_mul]
    | @homogeneous i a =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add b b' hb hb' => rw [mul_add, hadd, hadd, hb, hb', mul_add]
      | @homogeneous j b =>
        rw [hof (i + j) _ (SetLike.mul_mem_graded a.2 b.2), hof i _ a.2, hof j _ b.2, map_mul]
        by_cases hi : i = 0
        · subst hi
          by_cases hj : j = 0
          · simp [hj]
          · simp [hj]
        · rw [ite_eq_right hi, zero_mul]
          split_ifs with hij
          · have hj : j = -i := by omega
            subst hj
            exact hzero i a b hi a.2 b.2
          · rfl
  let y : A →ₐ[K] K :=
    { toFun := fun a => x (DirectSum.decompose 𝒜 a 0)
      map_one' := by rw [hof 0 1 SetLike.GradedOne.one_mem, ite_eq_left rfl, map_one]
      map_mul' := hmul
      map_zero' := by simp
      map_add' := hadd
      commutes' := fun c => by rw [hof 0 _ (hK c), ite_eq_left rfl, AlgHom.commutes] }
  obtain ⟨t, ht⟩ := hclosed y fun a ha => ha 0
  obtain ⟨a, ha, hxa⟩ := (hS d).mp hd
  have h1 := ht d a ha
  change x (DirectSum.decompose 𝒜 a 0) = _ at h1
  rw [hof d a ha, ite_eq_right hd0] at h1
  exact mul_ne_zero (t ^ d).ne_zero hxa h1.symm

/-- Let `φ : A → B` be a graded map of `ℤ`-graded `K`-algebras and `x` a `K`-point of `B`. If the
orbit of the image of `x` is closed and has the same stabilizer as `x`, then the functions on the
orbit of `x` all come from `A`: every `b` differs from some `φ a` by a function all of whose
homogeneous parts vanish at `x`. -/
theorem exists_sub_vanishing_of_closed_orbit {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {A : Type v} [CommRing A] [Algebra K A] {A₀ : Type w} [CommRing A₀] [Algebra A₀ A]
    (𝒜 : ℤ → Submodule A₀ A) [GradedRing 𝒜] (hK𝒜 : ∀ c : K, algebraMap K A c ∈ 𝒜 0)
    {B : Type v} [CommRing B] [Algebra K B] {B₀ : Type w} [CommRing B₀] [Algebra B₀ B]
    (ℬ : ℤ → Submodule B₀ B) [GradedRing ℬ]
    (φ : A →ₐ[K] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) (x : B →ₐ[K] K)
    (hclosed : ∀ y : A →ₐ[K] K,
      (∀ a, (∀ d, x (φ (DirectSum.decompose 𝒜 a d)) = 0) → y a = 0) →
        ∃ t : Kˣ, ∀ d, ∀ a ∈ 𝒜 d, y a = ((t ^ d : Kˣ) : K) * x (φ a))
    (hstab : ∀ t : Kˣ, (∀ d, ∀ a ∈ 𝒜 d, ((t ^ d : Kˣ) : K) * x (φ a) = x (φ a)) →
      ∀ d, ∀ b ∈ ℬ d, ((t ^ d : Kˣ) : K) * x b = x b)
    (b : B) : ∃ a : A, ∀ d, x (DirectSum.decompose ℬ (b - φ a) d) = 0 := by
  classical
  let S : AddSubmonoid ℤ :=
    { carrier := {d | ∃ a ∈ 𝒜 d, x (φ a) ≠ 0}
      zero_mem' := ⟨1, SetLike.GradedOne.one_mem, by simp⟩
      add_mem' := fun {i j} ⟨a, ha, hxa⟩ ⟨a', ha', hxa'⟩ =>
        ⟨a * a', SetLike.mul_mem_graded ha ha', by
          rw [map_mul, map_mul]
          exact mul_ne_zero hxa hxa'⟩ }
  have hS : ∀ d, d ∈ S ↔ ∃ a ∈ 𝒜 d, (x.comp φ) a ≠ 0 := fun d => Iff.rfl
  let H : AddSubgroup ℤ :=
    { S with
      neg_mem' := fun {d} hd =>
        neg_mem_degrees_of_closed_orbit 𝒜 hK𝒜 (x.comp φ) hclosed S hS hd }
  obtain ⟨n, hn⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one H
  have hHn : ∀ d, d ∈ S ↔ n ∣ d := by
    intro d
    change d ∈ H ↔ _
    rw [← hn, zsmul_one, Int.cast_id, Int.mem_zmultiples_iff]
  obtain ⟨t, ht⟩ := exists_unit_zpow_eq_one_iff K n
  have hdeg : ∀ d, ∀ b ∈ ℬ d, x b ≠ 0 → d ∈ S := by
    intro d b hb hxb
    rw [hHn, ← ht]
    have h1 := hstab t (fun i a ha => by
      by_cases hxa : x (φ a) = 0
      · rw [hxa, mul_zero]
      · rw [(ht i).mpr ((hHn i).mp ⟨a, ha, hxa⟩), Units.val_one, one_mul]) d b hb
    exact Units.ext (mul_right_cancel₀ hxb (h1.trans (one_mul _).symm))
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => exact ⟨0, fun d => by simp⟩
  | add b b' hb hb' =>
    obtain ⟨a, ha⟩ := hb
    obtain ⟨a', ha'⟩ := hb'
    refine ⟨a + a', fun d => ?_⟩
    rw [map_add, add_sub_add_comm, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, map_add, ha, ha', add_zero]
  | @homogeneous i b =>
    by_cases hxb : x b = 0
    · refine ⟨0, fun d => ?_⟩
      rw [map_zero, sub_zero]
      by_cases h : i = d
      · subst h
        rw [DirectSum.decompose_of_mem_same ℬ b.2, hxb]
      · rw [DirectSum.decompose_of_mem_ne ℬ b.2 h, map_zero]
    · obtain ⟨a, ha, hxa⟩ := hdeg i b b.2 hxb
      have hmem : algebraMap K A (x b / x (φ a)) * a ∈ 𝒜 i := by
        have h1 := SetLike.mul_mem_graded (hK𝒜 (x b / x (φ a))) ha
        rwa [zero_add] at h1
      refine ⟨algebraMap K A (x b / x (φ a)) * a, fun d => ?_⟩
      have h2 : (b : B) - φ (algebraMap K A (x b / x (φ a)) * a) ∈ ℬ i :=
        sub_mem b.2 (hφ i _ hmem)
      by_cases h : i = d
      · subst h
        rw [DirectSum.decompose_of_mem_same ℬ h2, map_sub, map_mul, map_mul, AlgHom.commutes,
          AlgHom.commutes, Algebra.algebraMap_self_apply, div_mul_cancel₀ _ hxa, sub_self]
      · rw [DirectSum.decompose_of_mem_ne ℬ h2 h, map_zero]

end HodgeAtoms
