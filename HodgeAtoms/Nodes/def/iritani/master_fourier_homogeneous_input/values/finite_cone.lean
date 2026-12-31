module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_finite
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Finitely many decompositions into nonzero pieces of an element of a product cone
`cone × ⊤`, where the cone is a submonoid of an additive commutative group on which a
homomorphism to the reals is strictly positive on nonzero elements with finite sublevel
sets. The energy is that homomorphism plus the total bulk monomial degree. -/
@[blueprint "master_fourier_homogeneous_input_values_finite_cone"]
theorem finite_lists_prod_cone {Λ J : Type*} [AddCommGroup Λ] [LinearOrder J]
    [DecidableEq J]
    (cone : AddSubmonoid Λ) (φ : Λ →+ ℝ)
    (hφpos : ∀ l ∈ cone, l ≠ 0 → 0 < φ l)
    (hφfin : ∀ B : ℝ, {l : Λ | l ∈ cone ∧ φ l ≤ B}.Finite)
    (x : Λ × (J →₀ ℕ)) (hx : x ∈ cone.prod ⊤) :
    {fs : List (Λ × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ cone.prod ⊤ ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  let msum : (J →₀ ℕ) →+ ℝ :=
    { toFun := fun m => m.sum (fun j e => (e : ℝ))
      map_zero' := by simp
      map_add' := fun m m' => Finsupp.sum_add_index (fun j _ => by simp)
        (fun j _ a b => by simp [Nat.cast_add]) }
  have hmsum_apply : ∀ m : J →₀ ℕ, msum m = m.sum (fun j e => (e : ℝ)) := fun m => rfl
  have hfinIic : ∀ x : J →₀ ℕ, (Set.Iic x).Finite := by
    intro x
    have h1 : Set.Iic x = ↑(Finset.Icc ⊥ x) := by
      ext m
      simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨fun h => ⟨bot_le, h⟩, fun h => h.2⟩
    rw [h1]
    exact Finset.finite_toSet _
  refine AddSubmonoid.finite_lists_sum (cone.prod ⊤)
    (fun y : Λ × (J →₀ ℕ) => φ y.1 + msum y.2) (fun y1 y2 : Λ × (J →₀ ℕ) => y1.2 ≤ y2.2)
    ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    have h1 : (0 : ℝ) ≤ φ y.1 := by
      by_cases hy1 : y.1 = 0
      · rw [hy1, map_zero]
      · exact le_of_lt (hφpos y.1 (AddSubmonoid.mem_prod.mp hy).1 hy1)
    have h2 : (0 : ℝ) ≤ msum y.2 := by
      rw [hmsum_apply]
      exact Finsupp.sum_nonneg (fun j _ => by exact_mod_cast Nat.zero_le (y.2 j))
    linarith
  · intro y hy hy0
    by_cases hy1 : y.1 = 0
    · have hm0 : y.2 ≠ 0 := fun hm => hy0 (Prod.ext hy1 hm)
      have hsumm : (0 : ℝ) < msum y.2 := by
        rw [hmsum_apply]
        obtain ⟨j, hj⟩ : ∃ j, y.2 j ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hm0 (Finsupp.ext hcon)
        have hle : ((y.2 j : ℕ) : ℝ) ≤ y.2.sum (fun j e => (e : ℝ)) := by
          have h := Finsupp.single_le_sum y.2 (g := fun j e => (e : ℝ))
            (fun i e => Nat.cast_nonneg e) j
          rwa [Finsupp.sum_single_index (by simp)] at h
        have hpos : (0 : ℝ) < ((y.2 j : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
        linarith
      have hφ0 : φ y.1 = 0 := by rw [hy1, map_zero]
      linarith
    · have h1 : (0 : ℝ) < φ y.1 := hφpos y.1 (AddSubmonoid.mem_prod.mp hy).1 hy1
      have h2 : (0 : ℝ) ≤ msum y.2 := by
        rw [hmsum_apply]
        exact Finsupp.sum_nonneg (fun j _ => by exact_mod_cast Nat.zero_le (y.2 j))
      linarith
  · intro a ha b hb
    show φ a.1 + msum a.2 + (φ b.1 + msum b.2) ≤ φ (a + b).1 + msum (a + b).2
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    linarith
  · intro y z _ _
    intro j
    show y.2 j ≤ y.2 j + z.2 j
    omega
  · intro x'
    refine Set.Finite.subset (Set.Finite.prod (hφfin (φ x'.1 + msum x'.2))
      (hfinIic x'.2)) ?_
    rintro ⟨l, m⟩ ⟨hmem, hE, hmle⟩
    refine ⟨⟨(AddSubmonoid.mem_prod.mp hmem).1, ?_⟩, hmle⟩
    have hsumm : (0 : ℝ) ≤ msum m := by
      rw [hmsum_apply]
      exact Finsupp.sum_nonneg (fun j _ => by exact_mod_cast Nat.zero_le (m j))
    change φ l + msum m ≤ φ x'.1 + msum x'.2 at hE
    linarith

/-- The submonoid of pairs `((l, t), m)` with `l` in a cone and `t` at least
`-bound l m`, for a superadditive pole bound vanishing at zero. -/
@[blueprint "master_fourier_homogeneous_input_values_pole_cone"]
def poleConeSubmonoid {Λ J : Type*} [AddCommGroup Λ]
    (cone : AddSubmonoid Λ) (bound : Λ → (J →₀ ℕ) → ℕ)
    (hsuper : ∀ l ∈ cone, ∀ l' ∈ cone, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (h0 : bound 0 0 = 0) : AddSubmonoid ((Λ × ℤ) × (J →₀ ℕ)) where
  carrier := {y | y.1.1 ∈ cone ∧ -(bound y.1.1 y.2 : ℤ) ≤ y.1.2}
  zero_mem' := by
    refine ⟨zero_mem _, ?_⟩
    simp [h0]
  add_mem' := by
    intro y z hy hz
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨hz1, hz2⟩ := hz
    refine ⟨add_mem hy1 hz1, ?_⟩
    have h := hsuper y.1.1 hy1 z.1.1 hz1 y.2 z.2
    have h' : ((bound y.1.1 y.2 + bound z.1.1 z.2 : ℕ) : ℤ) ≤
        (bound (y.1.1 + z.1.1) (y.2 + z.2) : ℤ) := by exact_mod_cast h
    push_cast at h'
    show -(bound (y + z).1.1 (y + z).2 : ℤ) ≤ (y + z).1.2
    simp only [Prod.fst_add, Prod.snd_add]
    linarith

/-- Membership in the pole cone submonoid. -/
@[blueprint "master_fourier_homogeneous_input_values_pole_cone_mem"]
theorem poleConeSubmonoid_mem {Λ J : Type*} [AddCommGroup Λ]
    (cone : AddSubmonoid Λ) (bound : Λ → (J →₀ ℕ) → ℕ)
    (hsuper : ∀ l ∈ cone, ∀ l' ∈ cone, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (h0 : bound 0 0 = 0) (y : (Λ × ℤ) × (J →₀ ℕ)) :
    y ∈ poleConeSubmonoid cone bound hsuper h0 ↔
      y.1.1 ∈ cone ∧ -(bound y.1.1 y.2 : ℤ) ≤ y.1.2 := Iff.rfl

/-- Finitely many decompositions into nonzero pieces of an element of a pole cone,
where the underlying cone has a strictly positive real homomorphism with finite
sublevel sets. The energy is that homomorphism, the shifted ramified exponent
`t + bound l m`, and the total bulk degree. -/
@[blueprint "master_fourier_homogeneous_input_values_pole_finite"]
theorem finite_lists_pole_cone {Λ J : Type*} [AddCommGroup Λ] [LinearOrder J]
    [DecidableEq J]
    (cone : AddSubmonoid Λ) (bound : Λ → (J →₀ ℕ) → ℕ)
    (hsuper : ∀ l ∈ cone, ∀ l' ∈ cone, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (h0 : bound 0 0 = 0)
    (φ : Λ →+ ℝ)
    (hφpos : ∀ l ∈ cone, l ≠ 0 → 0 < φ l)
    (hφfin : ∀ B : ℝ, {l : Λ | l ∈ cone ∧ φ l ≤ B}.Finite)
    (x : (Λ × ℤ) × (J →₀ ℕ)) (hx : x ∈ poleConeSubmonoid cone bound hsuper h0) :
    {fs : List ((Λ × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ poleConeSubmonoid cone bound hsuper h0 ∧ y ≠ 0) ∧
        fs.sum = x}.Finite := by
  let msum : (J →₀ ℕ) →+ ℝ :=
    { toFun := fun m => m.sum (fun j e => (e : ℝ))
      map_zero' := by simp
      map_add' := fun m m' => Finsupp.sum_add_index (fun j _ => by simp)
        (fun j _ a b => by simp [Nat.cast_add]) }
  have hmsum_apply : ∀ m : J →₀ ℕ, msum m = m.sum (fun j e => (e : ℝ)) := fun m => rfl
  have hφnn : ∀ l ∈ cone, (0 : ℝ) ≤ φ l := by
    intro l hl
    by_cases hl0 : l = 0
    · rw [hl0, map_zero]
    · exact le_of_lt (hφpos l hl hl0)
  have hmsumnn : ∀ m : J →₀ ℕ, (0 : ℝ) ≤ msum m := by
    intro m
    rw [hmsum_apply]
    exact Finsupp.sum_nonneg (fun j _ => by exact_mod_cast Nat.zero_le (m j))
  have hmsumpos : ∀ m : J →₀ ℕ, m ≠ 0 → (0 : ℝ) < msum m := by
    intro m hm0
    rw [hmsum_apply]
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm0 (Finsupp.ext hcon)
    have hle : ((m j : ℕ) : ℝ) ≤ m.sum (fun j e => (e : ℝ)) := by
      have h := Finsupp.single_le_sum m (g := fun j e => (e : ℝ))
        (fun i e => Nat.cast_nonneg e) j
      rwa [Finsupp.sum_single_index (by simp)] at h
    have hpos : (0 : ℝ) < ((m j : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    linarith
  have htpos : ∀ y : (Λ × ℤ) × (J →₀ ℕ), y ∈ poleConeSubmonoid cone bound hsuper h0 →
      (0 : ℝ) ≤ ((y.1.2 + (bound y.1.1 y.2 : ℤ) : ℤ) : ℝ) := by
    intro y hy
    have h := (poleConeSubmonoid_mem cone bound hsuper h0 y).mp hy
    have hnn : (0 : ℤ) ≤ y.1.2 + (bound y.1.1 y.2 : ℤ) := by linarith [h.2]
    exact_mod_cast hnn
  have hfinIic : ∀ x : J →₀ ℕ, (Set.Iic x).Finite := by
    intro x
    have h1 : Set.Iic x = ↑(Finset.Icc ⊥ x) := by
      ext m
      simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨fun h => ⟨bot_le, h⟩, fun h => h.2⟩
    rw [h1]
    exact Finset.finite_toSet _
  have hfinIicNat : ∀ N : ℕ, (Set.Iic N).Finite := by
    intro N
    have h1 : Set.Iic N = ↑(Finset.Icc ⊥ N) := by
      ext m
      simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨fun h => ⟨bot_le, h⟩, fun h => h.2⟩
    rw [h1]
    exact Finset.finite_toSet _
  refine AddSubmonoid.finite_lists_sum (poleConeSubmonoid cone bound hsuper h0)
    (fun y : (Λ × ℤ) × (J →₀ ℕ) =>
      φ y.1.1 + ((y.1.2 + (bound y.1.1 y.2 : ℤ) : ℤ) : ℝ) + msum y.2)
    (fun y1 y2 : (Λ × ℤ) × (J →₀ ℕ) => y1.2 ≤ y2.2) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    have h1 : (0 : ℝ) ≤ φ y.1.1 :=
      hφnn y.1.1 ((poleConeSubmonoid_mem cone bound hsuper h0 y).mp hy).1
    have h2 := htpos y hy
    have h3 := hmsumnn y.2
    linarith
  · intro y hy hy0
    have hmem := (poleConeSubmonoid_mem cone bound hsuper h0 y).mp hy
    have h1 : (0 : ℝ) ≤ φ y.1.1 := hφnn y.1.1 hmem.1
    have h2 := htpos y hy
    have h3 := hmsumnn y.2
    by_cases hl : y.1.1 = 0
    · by_cases hm : y.2 = 0
      · have ht : y.1.2 ≠ 0 := fun ht => hy0 (Prod.ext (Prod.ext hl ht) hm)
        have hb : bound y.1.1 y.2 = 0 := by rw [hl, hm]; exact h0
        have ht0 : (0 : ℤ) ≤ y.1.2 := by
          have h := hmem.2
          rw [hb] at h
          simpa using h
        have htpos' : (0 : ℝ) < ((y.1.2 + (bound y.1.1 y.2 : ℤ) : ℤ) : ℝ) := by
          rw [hb]
          simp only [Nat.cast_zero, add_zero]
          exact_mod_cast lt_of_le_of_ne ht0 (Ne.symm ht)
        have hφ0 : φ y.1.1 = 0 := by rw [hl, map_zero]
        linarith
      · have h4 : (0 : ℝ) < msum y.2 := hmsumpos y.2 hm
        linarith
    · have h4 : (0 : ℝ) < φ y.1.1 := hφpos y.1.1 hmem.1 hl
      linarith
  · intro a ha b hb
    have ham := (poleConeSubmonoid_mem cone bound hsuper h0 a).mp ha
    have hbm := (poleConeSubmonoid_mem cone bound hsuper h0 b).mp hb
    have h := hsuper a.1.1 ham.1 b.1.1 hbm.1 a.2 b.2
    show (φ a.1.1 + ((a.1.2 + (bound a.1.1 a.2 : ℤ) : ℤ) : ℝ) + msum a.2) +
        (φ b.1.1 + ((b.1.2 + (bound b.1.1 b.2 : ℤ) : ℤ) : ℝ) + msum b.2) ≤
      φ (a + b).1.1 + (((a + b).1.2 + (bound (a + b).1.1 (a + b).2 : ℤ) : ℤ) : ℝ) +
        msum (a + b).2
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    have h'' : ((bound (a.1.1 + b.1.1) (a.2 + b.2) : ℕ) : ℝ) ≥
        ((bound a.1.1 a.2 : ℕ) : ℝ) + ((bound b.1.1 b.2 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast
    linarith
  · intro y z _ _
    intro j
    show y.2 j ≤ y.2 j + z.2 j
    omega
  · intro x'
    have hS3 : {n : ℕ | (n : ℝ) ≤ φ x'.1.1 +
        ((x'.1.2 + (bound x'.1.1 x'.2 : ℤ) : ℤ) : ℝ) + msum x'.2}.Finite := by
      obtain ⟨N, hN⟩ := exists_nat_gt (φ x'.1.1 +
        ((x'.1.2 + (bound x'.1.1 x'.2 : ℤ) : ℤ) : ℝ) + msum x'.2)
      refine Set.Finite.subset (hfinIicNat N) fun n hn => ?_
      have hlt : (n : ℝ) < (N : ℝ) := lt_of_le_of_lt hn hN
      exact_mod_cast hlt.le
    refine Set.Finite.of_injOn
      (f := fun y : (Λ × ℤ) × (J →₀ ℕ) =>
        (y.1.1, y.2, (y.1.2 + (bound y.1.1 y.2 : ℤ)).toNat))
      (t := {l : Λ | l ∈ cone ∧ φ l ≤ φ x'.1.1 +
          ((x'.1.2 + (bound x'.1.1 x'.2 : ℤ) : ℤ) : ℝ) + msum x'.2} ×ˢ
        (Set.Iic x'.2 ×ˢ {n : ℕ | (n : ℝ) ≤ φ x'.1.1 +
          ((x'.1.2 + (bound x'.1.1 x'.2 : ℤ) : ℤ) : ℝ) + msum x'.2})) ?_ ?_
      ((hφfin _).prod ((hfinIic _).prod hS3))
    · rintro y ⟨hmem, hE, hmle⟩
      have hym := (poleConeSubmonoid_mem cone bound hsuper h0 y).mp hmem
      have hφle : φ y.1.1 ≤ φ x'.1.1 +
          ((x'.1.2 + (bound x'.1.1 x'.2 : ℤ) : ℤ) : ℝ) + msum x'.2 := by
        have h2 := htpos y hmem
        have h3 := hmsumnn y.2
        change φ y.1.1 + ((y.1.2 + (bound y.1.1 y.2 : ℤ) : ℤ) : ℝ) + msum y.2 ≤
          φ x'.1.1 + ((x'.1.2 + (bound x'.1.1 x'.2 : ℤ) : ℤ) : ℝ) + msum x'.2 at hE
        linarith
      have hule : (((y.1.2 + (bound y.1.1 y.2 : ℤ)).toNat : ℕ) : ℝ) ≤ φ x'.1.1 +
          ((x'.1.2 + (bound x'.1.1 x'.2 : ℤ) : ℤ) : ℝ) + msum x'.2 := by
        have hnn : (0 : ℤ) ≤ y.1.2 + (bound y.1.1 y.2 : ℤ) := by linarith [hym.2]
        have hu : (((y.1.2 + (bound y.1.1 y.2 : ℤ)).toNat : ℝ)) =
            ((y.1.2 + (bound y.1.1 y.2 : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [hu]
        have h1 := hφnn y.1.1 hym.1
        have h3 := hmsumnn y.2
        change φ y.1.1 + ((y.1.2 + (bound y.1.1 y.2 : ℤ) : ℤ) : ℝ) + msum y.2 ≤
          φ x'.1.1 + ((x'.1.2 + (bound x'.1.1 x'.2 : ℤ) : ℤ) : ℝ) + msum x'.2 at hE
        linarith
      exact ⟨⟨hym.1, hφle⟩, hmle, hule⟩
    · intro y hy z hz hyz
      have hym := (poleConeSubmonoid_mem cone bound hsuper h0 y).mp hy.1
      have hzm := (poleConeSubmonoid_mem cone bound hsuper h0 z).mp hz.1
      dsimp only at hyz
      have hl : y.1.1 = z.1.1 := congrArg (fun w : Λ × (J →₀ ℕ) × ℕ => w.1) hyz
      have hm : y.2 = z.2 := congrArg (fun w : Λ × (J →₀ ℕ) × ℕ => w.2.1) hyz
      have hu : (y.1.2 + (bound y.1.1 y.2 : ℤ)).toNat =
          (z.1.2 + (bound z.1.1 z.2 : ℤ)).toNat :=
        congrArg (fun w : Λ × (J →₀ ℕ) × ℕ => w.2.2) hyz
      have hyn : (0 : ℤ) ≤ y.1.2 + (bound y.1.1 y.2 : ℤ) := by linarith [hym.2]
      have hzn : (0 : ℤ) ≤ z.1.2 + (bound z.1.1 z.2 : ℤ) := by linarith [hzm.2]
      have hu' : y.1.2 + (bound y.1.1 y.2 : ℤ) = z.1.2 + (bound z.1.1 z.2 : ℤ) := by
        have h := congrArg (fun n : ℕ => (n : ℤ)) hu
        rw [Int.toNat_of_nonneg hyn, Int.toNat_of_nonneg hzn] at h
        exact h
      rw [hl, hm] at hu'
      have ht : y.1.2 = z.1.2 := by omega
      exact Prod.ext (Prod.ext hl ht) hm

end HodgeAtoms
