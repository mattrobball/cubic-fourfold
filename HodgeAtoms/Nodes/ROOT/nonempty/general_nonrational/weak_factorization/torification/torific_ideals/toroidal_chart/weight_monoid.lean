module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Order.WellQuasiOrder
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# The monoid of a chart of the blow-up of a torific ideal

The monomials `z^m` with `m_i ≥ 0` for `i` outside a set `U` of units, together with the quotients
of a product of monomials of prescribed weights `c_j` by a fixed such product, generate a monoid.
Its saturation is cut out by finitely many linear forms, and it splits off the directions in which
the fixed product does not vanish.
-/

public section

namespace HodgeAtoms

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The saturation of a finitely generated monoid of integral vectors is cut out by finitely many
integral linear forms. -/
theorem exists_finset_mem_nsmulSaturation_iff {S : AddSubmonoid (n → ℤ)} (hS : S.FG) :
    ∃ L : Finset (n → ℤ), ∀ x, x ∈ S.nsmulSaturation ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i := by
  classical
  obtain ⟨G, hG, hGfin⟩ := (AddSubmonoid.fg_iff _).mp hS
  let κ : (n → ℤ) →+ (n → ℚ) := (Int.castAddHom ℚ).compLeft n
  have hκ : ∀ x i, κ x i = (x i : ℚ) := fun _ _ => rfl
  have hκinj : Function.Injective κ := fun x y h => funext fun i => by
    have := congrFun h i
    rwa [hκ, hκ, Int.cast_inj] at this
  let C : PointedCone ℚ (n → ℚ) := Submodule.span _ (κ '' G)
  have hC : C.FG := Submodule.fg_span (hGfin.image κ)
  -- points of the cone have a multiple in the monoid
  have hmul : ∀ y ∈ C, ∃ k : ℕ, 0 < k ∧ ∃ x ∈ S, κ x = k • y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, hg, rfl⟩ := hy
      exact ⟨1, one_pos, g, hG ▸ AddSubmonoid.subset_closure hg, (one_nsmul _).symm⟩
    | zero => exact ⟨1, one_pos, 0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨k, hk, x, hx, h1⟩ := hy
      obtain ⟨l, hl, w, hw, h2⟩ := hz
      refine ⟨l * k, Nat.mul_pos hl hk, l • x + k • w, add_mem (nsmul_mem hx _) (nsmul_mem hw _), ?_⟩
      rw [map_add, map_nsmul, map_nsmul, h1, h2, smul_add, mul_smul, mul_comm l k, mul_smul]
    | smul a y _ hy =>
      obtain ⟨k, hk, x, hx, h1⟩ := hy
      refine ⟨a.1.den * k, Nat.mul_pos a.1.den_pos hk, a.1.num.toNat • x, nsmul_mem hx _, ?_⟩
      rw [map_nsmul, h1]
      ext i
      have h2 : ((a.1.num.toNat : ℕ) : ℚ) = a.1 * a.1.den := by
        rw [Rat.mul_den_eq_num]
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr a.2)
      have h3 : (a • y) i = a.1 * y i := rfl
      simp only [Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, h2, h3, Nat.cast_mul]
      ring
  have hsat : ∀ x, x ∈ S.nsmulSaturation ↔ κ x ∈ C := by
    intro x
    rw [AddSubmonoid.mem_nsmulSaturation]
    constructor
    · rintro ⟨k, hk, hx⟩
      have h1 : κ (k • x) ∈ C := by
        have h2 : S ≤ C.toAddSubmonoid.comap κ := by
          rw [← hG, AddSubmonoid.closure_le]
          exact fun g hg => Submodule.subset_span ⟨g, hg, rfl⟩
        exact h2 hx
      have h3 := C.smul_mem (inv_nonneg.mpr (Nat.cast_nonneg k) : (0 : ℚ) ≤ (k : ℚ)⁻¹) h1
      convert h3 using 1
      ext i
      change κ x i = (k : ℚ)⁻¹ * κ (k • x) i
      rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
    · intro hx
      obtain ⟨k, hk, y, hy, h⟩ := hmul _ hx
      rw [← map_nsmul] at h
      exact ⟨k, hk, hκinj h ▸ hy⟩
  obtain ⟨s, hs⟩ := hC.cone_dualFG
  -- clear the denominators of the linear forms
  have hint : ∀ ℓ : Module.Dual ℚ (n → ℚ), ∃ l : n → ℤ, ∀ x : n → ℤ,
      0 ≤ ℓ (κ x) ↔ 0 ≤ ∑ i, l i * x i := by
    intro ℓ
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
      (Finset.univ.image fun i => ℓ (Pi.single i 1))
    choose l hl using fun i => hb _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hb0 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
    have h1 : ∀ x : n → ℤ, ((b : ℤ) : ℚ) * ℓ (κ x) = ((∑ i, l i * x i : ℤ) : ℚ) := by
      intro x
      have h2 : κ x = ∑ i, (x i : ℚ) • (Pi.single i 1 : n → ℚ) := by
        rw [← Finset.univ_sum_single (κ x)]
        exact Finset.sum_congr rfl fun i _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one, hκ]
      rw [h2, map_sum, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : ((l i : ℤ) : ℚ) = ((b : ℤ) : ℚ) * ℓ (Pi.single i 1) := by
        have := hl i
        rwa [Algebra.smul_def] at this
      rw [map_smul, smul_eq_mul, Int.cast_mul, h3]
      ring
    refine ⟨fun i => (b : ℤ).sign * l i, fun x => ?_⟩
    have h4 : ((∑ i, ((b : ℤ).sign * l i) * x i : ℤ) : ℚ) = |((b : ℤ) : ℚ)| * ℓ (κ x) := by
      have h5 : ∑ i, ((b : ℤ).sign * l i) * x i = (b : ℤ).sign * ∑ i, l i * x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [h5, Int.cast_mul, ← h1, ← mul_assoc, ← Int.cast_mul, Int.sign_mul_self_eq_abs,
        Int.cast_abs]
    rw [← Int.cast_nonneg_iff (R := ℚ), h4, mul_nonneg_iff_of_pos_left (abs_pos.mpr hb0)]
  choose l hl using hint
  refine ⟨s.image l, fun x => ?_⟩
  rw [hsat, ← hs, PointedCone.mem_dual]
  constructor
  · intro h m hm
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hm
    exact (hl ℓ x).mp (h hℓ)
  · intro h ℓ hℓ
    exact (hl ℓ x).mpr (h _ (Finset.mem_image_of_mem l hℓ))

omit [DecidableEq n] in
/-- The vectors that are nonnegative outside `U`, together with a set of vectors whose coordinates
outside `U` are bounded below, generate a finitely generated monoid. -/
theorem fg_closure_nonneg_union (U : Set n) (T : Set (n → ℤ)) (β : n → ℤ)
    (hT : ∀ t ∈ T, ∀ i, i ∉ U → β i ≤ t i) :
    (AddSubmonoid.closure ({x : n → ℤ | ∀ i, i ∉ U → 0 ≤ x i} ∪ T)).FG := by
  classical
  let E : Set (n → ℤ) := {x : n → ℤ | ∀ i, i ∉ U → 0 ≤ x i}
  let G : Set (n → ℤ) := Set.range (fun i : n => Pi.single i (1 : ℤ)) ∪
    (fun i : n => -Pi.single i (1 : ℤ)) '' U
  have hG : G.Finite := (Set.finite_range _).union (Set.toFinite _)
  have hEG : ∀ x ∈ E, x ∈ AddSubmonoid.closure G := by
    intro x hx
    rw [← Finset.univ_sum_single x]
    refine sum_mem fun i _ => ?_
    have h1 : ∀ a : ℕ, Pi.single i (a : ℤ) ∈ AddSubmonoid.closure G := fun a => by
      have h2 : Pi.single i (a : ℤ) = a • (Pi.single i (1 : ℤ) : n → ℤ) := by
        rw [← Pi.single_smul, nsmul_eq_mul, mul_one]
      rw [h2]
      exact nsmul_mem (AddSubmonoid.subset_closure (Or.inl ⟨i, rfl⟩)) a
    by_cases hi : 0 ≤ x i
    · rw [← Int.toNat_of_nonneg hi]
      exact h1 _
    · have hU : i ∈ U := by
        by_contra h
        exact hi (hx i h)
      have h2 : Pi.single i (x i) = (-x i).toNat • (-Pi.single i (1 : ℤ) : n → ℤ) := by
        rw [smul_neg, ← Pi.single_smul, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (by lia),
          Pi.single_neg, neg_neg]
      rw [h2]
      exact nsmul_mem (AddSubmonoid.subset_closure (Or.inr ⟨i, hU, rfl⟩)) _
  -- finitely many elements of `T` generate it over `E`
  let δ : (n → ℤ) → ({i // i ∉ U} → ℕ) := fun t i => (t i - β i).toNat
  let M : Set ({i // i ∉ U} → ℕ) := {d | Minimal (· ∈ δ '' T) d}
  have hM : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain
    (fun a ha b hb hne hab => hne (le_antisymm hab (hb.2 ha.1 hab)))
  choose! r hr using fun d (hd : d ∈ M) => hd.1
  have hTG : ∀ t ∈ T, t ∈ AddSubmonoid.closure (G ∪ r '' M) := by
    intro t ht
    obtain ⟨d, hd, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ δ '' T) (δ t) ⟨t, ht, rfl⟩
    have h1 : t - r d ∈ E := by
      intro i hi
      have h2 : (r d i - β i).toNat ≤ (t i - β i).toNat := by
        have h3 := hd ⟨i, hi⟩
        rwa [← (hr d hm).2] at h3
      have h4 := hT _ (hr d hm).1 i hi
      have h5 := hT t ht i hi
      change 0 ≤ t i - r d i
      lia
    rw [← sub_add_cancel t (r d)]
    exact add_mem (AddSubmonoid.closure_mono Set.subset_union_left (hEG _ h1))
      (AddSubmonoid.subset_closure (Or.inr ⟨d, hm, rfl⟩))
  refine (AddSubmonoid.fg_iff _).mpr ⟨G ∪ r '' M, le_antisymm ?_ ?_, hG.union (hM.image r)⟩
  · rw [AddSubmonoid.closure_le]
    rintro x (hx | ⟨d, hd, rfl⟩)
    · refine AddSubmonoid.subset_closure (Or.inl ?_)
      rcases hx with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
      · intro j _
        change (0 : ℤ) ≤ (Pi.single i 1 : n → ℤ) j
        rw [Pi.single_apply]
        split <;> norm_num
      · intro j hj
        have h1 : j ≠ i := fun h => hj (h ▸ hi)
        simp [Pi.single_eq_of_ne h1]
    · exact AddSubmonoid.subset_closure (Or.inr (hr d hd).1)
  · rw [AddSubmonoid.closure_le]
    rintro x (hx | hx)
    · exact AddSubmonoid.closure_mono Set.subset_union_left (hEG x hx)
    · exact hTG x hx

/-- Let `z_i` have weight `wt e_i`, let the coordinates outside `U` be allowed only nonnegative
exponents, and let `b_j` be exponents. Let `P` be the saturation of the monoid
generated by the exponents nonnegative outside `U` and the differences of the products of monomials
of weights `c_j` with the product of the `b_j`. For a set `F` of coordinates outside `U` which occur
in no `b_j`, and exponents `d_i` of the same weight as `e_i` for `i` in `F`, moving the coordinates
in `F` to the `d_i` preserves `P`, the coordinates in `F` of the elements of `P` are nonnegative,
and the exponents moved into `P` are cut out by finitely many linear forms. -/
private theorem exists_finset_weightMonoid {J : Type*} [Fintype J] (U : Set n) (wt : (n → ℤ) →+ ℤ)
    (c : J → ℤ) (b : J → n → ℤ) (F : Finset n) (hFU : ∀ i ∈ F, i ∉ U)
    (hFb : ∀ i ∈ F, ∀ j, b j i = 0) (d : n → n → ℤ)
    (hd : ∀ i, ∀ k, k ∉ U → 0 ≤ d i k) (hdw : ∀ i, wt (d i) = wt (Pi.single i 1))
    (P : AddSubmonoid (n → ℤ))
    (hP : P = (AddSubmonoid.closure ({x : n → ℤ | ∀ i, i ∉ U → 0 ≤ x i} ∪
      {x | ∃ m : J → n → ℤ, (∀ j i, i ∉ U → 0 ≤ m j i) ∧ (∀ j, wt (m j) = c j) ∧
        x = ∑ j, m j - ∑ j, b j})).nsmulSaturation) :
    (∀ x ∈ P, x - ∑ i ∈ F, x i • (Pi.single i 1 - d i) ∈ P) ∧
      (∀ x ∈ P, ∀ i ∈ F, 0 ≤ x i) ∧
      ∃ L : Finset (n → ℤ), ∀ x, x - ∑ i ∈ F, x i • (Pi.single i 1 - d i) ∈ P ↔
        ∀ l ∈ L, 0 ≤ ∑ i, l i * x i := by
  classical
  let E : Set (n → ℤ) := {x : n → ℤ | ∀ i, i ∉ U → 0 ≤ x i}
  let D : Set (n → ℤ) := {x | ∃ m : J → n → ℤ, (∀ j i, i ∉ U → 0 ≤ m j i) ∧
    (∀ j, wt (m j) = c j) ∧ x = ∑ j, m j - ∑ j, b j}
  let φ : (n → ℤ) →+ (n → ℤ) := AddMonoidHom.id _ -
    ∑ i ∈ F, ((zmultiplesHom (n → ℤ)) (Pi.single i 1 - d i)).comp (Pi.evalAddMonoidHom _ i)
  have hφ : ∀ x, φ x = x - ∑ i ∈ F, x i • (Pi.single i 1 - d i) := fun x => by
    simp [φ, AddMonoidHom.finsetSum_apply]
  -- the coordinates outside `U` stay nonnegative
  have hφE : ∀ x ∈ E, φ x ∈ E := by
    intro x hx k hk
    have h1 : φ x k = (x k - ∑ i ∈ F, x i * (Pi.single i 1 : n → ℤ) k) +
        ∑ i ∈ F, x i * d i k := by
      rw [hφ, Pi.sub_apply, Finset.sum_apply, sub_add, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
    have h2 : ∑ i ∈ F, x i * (Pi.single i 1 : n → ℤ) k = if k ∈ F then x k else 0 := by
      simp [Pi.single_apply]
    rw [h1, h2]
    refine add_nonneg ?_ (Finset.sum_nonneg fun i hi => mul_nonneg (hx i (hFU i hi)) (hd i k hk))
    split_ifs
    · rw [sub_self]
    · rw [sub_zero]
      exact hx k hk
  have hφw : ∀ x, wt (φ x) = wt x := by
    intro x
    rw [hφ, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
    intro i hi
    rw [map_zsmul, map_sub, hdw, sub_self, smul_zero]
  have hφb : ∀ j, φ (b j) = b j := by
    intro j
    rw [hφ, Finset.sum_eq_zero, sub_zero]
    intro i hi
    rw [hFb i hi j, zero_smul]
  have hS : AddSubmonoid.closure (E ∪ D) ≤ (AddSubmonoid.closure (E ∪ D)).comap φ := by
    rw [AddSubmonoid.closure_le]
    rintro x (hx | ⟨m, hm, hw, rfl⟩)
    · exact AddSubmonoid.subset_closure (Or.inl (hφE x hx))
    · refine AddSubmonoid.subset_closure (Or.inr ⟨fun j => φ (m j), fun j => hφE _ (hm j),
        fun j => (hφw _).trans (hw j), ?_⟩)
      rw [map_sub, map_sum, map_sum, Finset.sum_congr rfl fun j _ => hφb j]
  have hφP : ∀ x ∈ P, φ x ∈ P := by
    intro x hx
    rw [hP, AddSubmonoid.mem_nsmulSaturation] at hx ⊢
    obtain ⟨k, hk, h⟩ := hx
    exact ⟨k, hk, by rw [← map_nsmul]; exact hS h⟩
  refine ⟨fun x hx => hφ x ▸ hφP x hx, ?_, ?_⟩
  · intro x hx i hi
    have hle : AddSubmonoid.closure (E ∪ D) ≤
        (AddSubmonoid.nonneg ℤ).comap (Pi.evalAddMonoidHom (fun _ : n => ℤ) i) := by
      rw [AddSubmonoid.closure_le]
      rintro y (hy | ⟨m, hm, -, rfl⟩)
      · exact hy i (hFU i hi)
      · change 0 ≤ (∑ j, m j - ∑ j, b j) i
        rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_apply,
          Finset.sum_eq_zero fun j _ => hFb i hi j, sub_zero]
        exact Finset.sum_nonneg fun j _ => hm j i (hFU i hi)
    rw [hP, AddSubmonoid.mem_nsmulSaturation] at hx
    obtain ⟨k, hk, h⟩ := hx
    have h1 : 0 ≤ (k • x) i := hle h
    rw [Pi.smul_apply, nsmul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hk)
  · have hfg : (AddSubmonoid.closure (E ∪ D)).FG := by
      refine fg_closure_nonneg_union U D (fun i => -∑ j, b j i) ?_
      rintro _ ⟨m, hm, -, rfl⟩ i hi
      rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hm j i hi
      lia
    obtain ⟨L, hL⟩ := exists_finset_mem_nsmulSaturation_iff hfg
    -- compose the linear forms with the projection
    refine ⟨L.image fun l k => ∑ i, l i * φ (Pi.single k 1) i, fun x => ?_⟩
    have h1 : ∀ l : n → ℤ, ∑ i, l i * φ x i =
        ∑ k, (∑ i, l i * φ (Pi.single k 1) i) * x k := by
      intro l
      have h2 : ∀ i, φ x i = ∑ k, φ (Pi.single k 1) i * x k := by
        intro i
        have h3 : x = ∑ k, x k • (Pi.single k 1 : n → ℤ) := by
          conv_lhs => rw [← Finset.univ_sum_single x]
          exact Finset.sum_congr rfl fun k _ => by
            rw [← Pi.single_smul, smul_eq_mul, mul_one]
        conv_lhs => rw [h3, map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun k _ => by
          rw [map_zsmul, Pi.smul_apply, smul_eq_mul, mul_comm]
      simp_rw [h2, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [← hφ, hP, hL]
    constructor
    · intro h l hl
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
      exact (h l' hl').trans_eq (h1 l')
    · intro h l hl
      rw [h1]
      exact h _ (Finset.mem_image_of_mem _ hl)

/-- Let `z_i`, `U`, `c_j`, `b_j` and `P` be as follows: the exponents outside `U` are nonnegative,
`b_j` is an exponent of weight `c_j`, and `P` is the saturation of the monoid generated by the
exponents nonnegative outside `U` and the differences of the products of monomials of weights `c_j`
with the product of the `b_j`. Suppose that the weight of every `z_i` outside `U` is one of the
`c_j` up to the weight of a monomial in the invertible coordinates. Then there are free coordinates
`v` of `P` of weight zero, with coordinate functions `φ` and complementary projection `ρ`, such that
`ρ` fixes the exponent of the product of the `b_j`, and in the monoid `P'` obtained by inverting the
`v` every exponent divides a multiple of that product. The monoid `P'` is cut out by finitely many linear forms. -/
theorem exists_chart_monoid {J : Type*} [Fintype J] [DecidableEq J] (U : Set n)
    (wt : (n → ℤ) →+ ℤ) (c : J → ℤ) (b : J → n → ℤ) (hb : ∀ j i, i ∉ U → 0 ≤ b j i)
    (hbw : ∀ j, wt (b j) = c j)
    (hU : ∀ i, i ∉ U → ∃ (j : J) (u : n → ℤ), (∀ k, k ∉ U → u k = 0) ∧
      wt (Pi.single i 1) = c j + wt u) (P : AddSubmonoid (n → ℤ))
    (hP : P = (AddSubmonoid.closure ({x : n → ℤ | ∀ i, i ∉ U → 0 ≤ x i} ∪
      {x | ∃ m : J → n → ℤ, (∀ j i, i ∉ U → 0 ≤ m j i) ∧ (∀ j, wt (m j) = c j) ∧
        x = ∑ j, m j - ∑ j, b j})).nsmulSaturation) :
    ∃ (F : Finset n) (v : F → n → ℤ) (φ : F → (n → ℤ) →+ ℤ) (ρ : (n → ℤ) →+ (n → ℤ))
      (P' : AddSubmonoid (n → ℤ)) (L : Finset (n → ℤ)),
      P ≤ P' ∧ (∀ i, v i ∈ P) ∧ (∀ x ∈ P, ∀ i, 0 ≤ φ i x) ∧ (∀ x, x ∈ P' ↔ ρ x ∈ P) ∧
      (∀ i j, φ i (v j) = if i = j then 1 else 0) ∧ (∀ i x, φ i (ρ x) = 0) ∧
      (∀ i, ρ (v i) = 0) ∧ (∀ x, ρ x + ∑ i, φ i x • v i = x) ∧ (∀ i, wt (v i) = 0) ∧
      (∀ x, x ∈ P' ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i) ∧
      ρ (∑ j, b j) = ∑ j, b j ∧ ∀ x, ∃ k : ℕ, k • ∑ j, b j - x ∈ P' := by
  classical
  let F : Finset n := Finset.univ.filter fun i => i ∉ U ∧ ∀ j, b j i = 0
  have hF : ∀ i, i ∈ F ↔ i ∉ U ∧ ∀ j, b j i = 0 := fun i => by simp [F]
  -- the exponents replacing the free coordinates
  have hd : ∀ i, ∃ d : n → ℤ, (∀ k, k ∉ U → 0 ≤ d k) ∧ wt d = wt (Pi.single i 1) ∧
      (i ∈ F → (∀ k ∈ F, d k = 0) ∧ Pi.single i 1 - d ∈ P) := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨j, u, hu, huw⟩ := hU i ((hF i).mp hi).1
      refine ⟨b j + u, fun k hk => ?_, ?_, fun _ => ⟨fun k hk => ?_, ?_⟩⟩
      · rw [Pi.add_apply, hu k hk, add_zero]
        exact hb j k hk
      · rw [map_add, hbw, huw]
      · rw [Pi.add_apply, hu k ((hF k).mp hk).1, ((hF k).mp hk).2 j, add_zero]
      · rw [hP]
        refine AddSubmonoid.le_nsmulSaturation (AddSubmonoid.subset_closure (Or.inr
          ⟨Function.update b j (Pi.single i 1 - u), fun j' k hk => ?_, fun j' => ?_, ?_⟩))
        · by_cases hj : j' = j
          · subst hj
            rw [Function.update_self, Pi.sub_apply, hu k hk, sub_zero]
            rw [Pi.single_apply]
            split <;> norm_num
          · rw [Function.update_of_ne hj]
            exact hb j' k hk
        · by_cases hj : j' = j
          · subst hj
            rw [Function.update_self, map_sub, huw, add_sub_cancel_right]
          · rw [Function.update_of_ne hj, hbw]
        · rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ b
            (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
          abel
    · exact ⟨Pi.single i 1, fun k _ => by
        rw [Pi.single_apply]
        split <;> norm_num, rfl,
        fun h => absurd h hi⟩
  choose d hdU hdw hdF using hd
  obtain ⟨h1, h2, L, hL⟩ := exists_finset_weightMonoid U wt c b F
    (fun i hi => ((hF i).mp hi).1) (fun i hi => ((hF i).mp hi).2) d hdU hdw P hP
  let v : F → n → ℤ := fun i => Pi.single i.1 1 - d i.1
  let φ : F → (n → ℤ) →+ ℤ := fun i => Pi.evalAddMonoidHom (fun _ : n => ℤ) i.1
  let ρ : (n → ℤ) →+ (n → ℤ) := AddMonoidHom.id _ -
    ∑ i : F, ((zmultiplesHom (n → ℤ)) (v i)).comp (φ i)
  have hρ : ∀ x, ρ x = x - ∑ i : F, x i.1 • v i := fun x => by
    simp [ρ, φ, AddMonoidHom.finsetSum_apply]
  have hρF : ∀ x, ρ x = x - ∑ i ∈ F, x i • (Pi.single i 1 - d i) := fun x => by
    rw [hρ, ← Finset.sum_coe_sort F]
  have hφv : ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
    intro i j
    change (Pi.single j.1 1 - d j.1 : n → ℤ) i.1 = _
    rw [Pi.sub_apply, (hdF j.1 j.2).1 i.1 i.2, sub_zero, Pi.single_apply]
    simp only [Subtype.ext_iff]
  have hdec : ∀ x, ρ x + ∑ i, φ i x • v i = x := fun x => by
    rw [hρ]
    exact sub_add_cancel _ _
  have hφρ : ∀ i x, φ i (ρ x) = 0 := by
    intro i x
    have h3 := congrArg (φ i) (hdec x)
    rw [map_add, map_sum, Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hφv],
      Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), smul_zero])
        (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl, smul_eq_mul, mul_one] at h3
    exact add_eq_right.mp h3
  have hρv : ∀ i, ρ (v i) = 0 := by
    intro i
    have h3 := hdec (v i)
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hφv, ite_eq_right hj, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h), hφv, ite_eq_left rfl, one_smul] at h3
    exact add_eq_right.mp h3
  have h3 : ρ (∑ j, b j) = ∑ j, b j := by
    have h4 : ∑ i ∈ F, (∑ j, b j) i • (Pi.single i 1 - d i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.sum_apply, Finset.sum_eq_zero fun j _ => ((hF i).mp hi).2 j, zero_smul]
    rw [hρF, h4, sub_zero]
  let P' : AddSubmonoid (n → ℤ) := P.comap ρ
  refine ⟨F, v, φ, ρ, P', L, fun x hx => ?_, fun i => (hdF i.1 i.2).2,
    fun x hx i => h2 x hx i.1 i.2, fun x => Iff.rfl, hφv, hφρ, hρv, hdec, fun i => ?_,
    fun x => ?_, h3, fun x => ?_⟩
  · change ρ x ∈ P
    rw [hρF]
    exact h1 x hx
  · change wt (Pi.single i.1 1 - d i.1) = 0
    rw [map_sub, hdw, sub_self]
  · change ρ x ∈ P ↔ _
    rw [hρF]
    exact hL x
  · -- the exponents outside `U` and `F` are positive in the product of the `b_j`
    refine ⟨∑ i, (ρ x i).natAbs, ?_⟩
    change ρ (_ - x) ∈ P
    rw [map_sub, map_nsmul, h3, hP]
    refine AddSubmonoid.le_nsmulSaturation (AddSubmonoid.subset_closure (Or.inl fun i hi => ?_))
    rw [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul]
    by_cases hiF : i ∈ F
    · rw [show ρ x i = 0 from hφρ ⟨i, hiF⟩ x, sub_zero]
      exact mul_nonneg (Int.natCast_nonneg _) (Finset.sum_nonneg fun j _ => hb j i hi)
    · have h4 : 1 ≤ ∑ j, b j i := by
        rw [hF, not_and, not_forall] at hiF
        obtain ⟨j, hj⟩ := hiF hi
        have h5 := Finset.single_le_sum (f := fun j => b j i) (fun j _ => hb j i hi)
          (Finset.mem_univ j)
        have h6 := hb j i hi
        have h7 : b j i ≤ ∑ j, b j i := h5
        lia
      have h5 : (ρ x i).natAbs ≤ ∑ i, (ρ x i).natAbs :=
        Finset.single_le_sum (f := fun i => (ρ x i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have h6 : ((∑ i, (ρ x i).natAbs : ℕ) : ℤ) * 1 ≤
          ((∑ i, (ρ x i).natAbs : ℕ) : ℤ) * ∑ j, b j i :=
        mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg _)
      lia

omit [Fintype n] [DecidableEq n] in
/-- Every element of the saturation of the monoid generated by the exponents nonnegative outside `U`
and the differences `t - m` with `t` nonnegative outside `U` becomes nonnegative outside `U` after
adding a multiple of `m`. -/
theorem exists_add_nsmul_nonneg (U : Set n) (m : n → ℤ) (hm : ∀ i, i ∉ U → 0 ≤ m i)
    (D : Set (n → ℤ)) (hD : ∀ x ∈ D, ∀ i, i ∉ U → 0 ≤ x i + m i) {x : n → ℤ}
    (hx : x ∈ (AddSubmonoid.closure ({x : n → ℤ | ∀ i, i ∉ U → 0 ≤ x i} ∪ D)).nsmulSaturation) :
    ∃ k : ℕ, ∀ i, i ∉ U → 0 ≤ (x + k • m) i := by
  have h1 : ∀ y ∈ AddSubmonoid.closure ({x : n → ℤ | ∀ i, i ∉ U → 0 ≤ x i} ∪ D),
      ∃ k : ℕ, ∀ i, i ∉ U → 0 ≤ (y + k • m) i := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨0, fun i hi => by rw [zero_smul, add_zero]; exact hy i hi⟩
      · exact ⟨1, fun i hi => by rw [one_smul]; exact hD y hy i hi⟩
    | zero => exact ⟨0, fun i _ => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨k, hk⟩ := hy
      obtain ⟨l, hl⟩ := hz
      refine ⟨k + l, fun i hi => ?_⟩
      have h2 : y + z + (k + l) • m = (y + k • m) + (z + l • m) := by
        rw [add_smul]
        abel
      rw [h2]
      exact add_nonneg (hk i hi) (hl i hi)
  rw [AddSubmonoid.mem_nsmulSaturation] at hx
  obtain ⟨l, hl, hx⟩ := hx
  obtain ⟨k, hk⟩ := h1 _ hx
  refine ⟨k, fun i hi => ?_⟩
  have h2 : 0 ≤ l • x i + k • m i := hk i hi
  change 0 ≤ x i + k • m i
  rw [nsmul_eq_mul, nsmul_eq_mul] at h2
  rw [nsmul_eq_mul]
  have h3 := hm i hi
  have h4 : (1 : ℤ) ≤ l := by exact_mod_cast hl
  by_contra h5
  push Not at h5
  have h6 : 0 ≤ (k : ℤ) * m i := mul_nonneg (Int.natCast_nonneg k) h3
  have h7 : x i ≤ 0 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h4) (neg_nonneg.mpr h7)]

end HodgeAtoms
