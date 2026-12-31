module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Order.Defs.LinearOrder
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import Mathlib.Algebra.Algebra.Defs
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra

public section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

/-- If the reindexed family vanishes at the image of `d` under an injective exponent map, the
original value at `d` vanishes. -/
theorem frameApprox_eq_zero_of_reindex_apply_eq_zero {D L M A : Type*} [AddCommMonoid A]
    {e : D → L} (hinj : Function.Injective e) {v : D → M → A} {out : L → M → A}
    (h : FourierCoefficientReindex e v out) {d : D} {m : M} (hz : out (e d) m = 0) :
    v d m = 0 := by
  with_reducible
  exact (fourierCoefficientReindex_apply_of_injective h hinj d m).symm.trans hz

/-- The scalar-multiple form: if the reindexing of `κ • v` vanishes at the image of `d` and
`κ ≠ 0`, then `v d` vanishes. -/
theorem frameApprox_smul_eq_zero_of_reindex_apply_eq_zero {D L M A : Type*} [AddCommMonoid A]
    [Module ℂ A] {e : D → L} (hinj : Function.Injective e) {κ : ℂ} (hκ : κ ≠ 0)
    {v : D → M → A} {out : L → M → A}
    (h : FourierCoefficientReindex e (fun d m => κ • v d m) out) {d : D} {m : M}
    (hz : out (e d) m = 0) : v d m = 0 := by
  have h0 := frameApprox_eq_zero_of_reindex_apply_eq_zero hinj h hz
  exact (smul_eq_zero.mp h0).resolve_left hκ

/-- The exponent map `(l, k) ↦ (l + a, stride * k + b)` is injective when `stride ≠ 0`. -/
theorem frameApprox_injective_prod_add_mul {L : Type*} [AddCommGroup L] {stride : ℤ}
    (hstride : stride ≠ 0) (a : L) (b : ℤ) :
    Function.Injective (fun p : L × ℤ => (p.1 + a, stride * p.2 + b)) := by
  rintro ⟨l1, k1⟩ ⟨l2, k2⟩ h
  have h1 : l1 + a = l2 + a := congrArg Prod.fst h
  have h2 : stride * k1 + b = stride * k2 + b := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel h1) (mul_left_cancel₀ hstride (add_right_cancel h2))

/-- The exponent map `(l, k) ↦ (l, stride * k + b)` is injective when `stride ≠ 0`. -/
theorem frameApprox_injective_prod_mul {L : Type*} [AddCommGroup L] {stride : ℤ}
    (hstride : stride ≠ 0) (b : ℤ) :
    Function.Injective (fun p : L × ℤ => (p.1, stride * p.2 + b)) := by
  have hmap : (fun p : L × ℤ => (p.1, stride * p.2 + b)) =
      (fun p : L × ℤ => (p.1 + (0 : L), stride * p.2 + b)) := by
    funext p
    simp
  rw [hmap]
  exact frameApprox_injective_prod_add_mul hstride 0 b

/-- The ramification stride `(s : ℤ) / (r - 1)` is `1` in the even case and `2` in the odd case;
in particular it is nonzero and at least `1`, and multiplied by the Laurent degree coefficient
`if Even r then -2 else -1` it gives `-2`. -/
theorem frameApprox_stride_eq {r : ℤ} (hr : 2 ≤ r) :
    (((ramificationIndex r hr : ℕ) : ℤ) / (r - 1) = if Even r then 1 else 2) ∧
      ((ramificationIndex r hr : ℕ) : ℤ) / (r - 1) ≠ 0 ∧
      1 ≤ ((ramificationIndex r hr : ℕ) : ℤ) / (r - 1) ∧
      ((ramificationIndex r hr : ℕ) : ℤ) / (r - 1) * (if Even r then -2 else -1) = -2 ∧
      ((ramificationIndex r hr : ℕ) : ℤ) ≠ 0 := by
  have hs : ((ramificationIndex r hr : ℕ) : ℤ) = if Even r then r - 1 else 2 * (r - 1) :=
    ramificationIndex_natCast r hr
  have hstroke : ((ramificationIndex r hr : ℕ) : ℤ) / (r - 1) =
      if Even r then 1 else 2 := by
    rw [hs]
    by_cases hev : Even r
    · rw [if_pos hev, if_pos hev, Int.ediv_self (by omega : r - 1 ≠ 0)]
    · rw [if_neg hev, if_neg hev, show (2 * (r - 1)) / (r - 1) = 2 from
        Int.ediv_eq_of_eq_mul_right (by omega) (by ring)]
  refine ⟨hstroke, ?_, ?_, ?_, ?_⟩
  · rw [hstroke]
    split_ifs <;> norm_num
  · rw [hstroke]
    split_ifs <;> norm_num
  · rw [hstroke]
    split_ifs <;> norm_num
  · rw [hs]
    split_ifs <;> omega

/-- A family whose reindexing along `(l, k) ↦ (l, stride * k + amp)` has, at each `l`, a pole
bound in the target second coordinate, is itself bounded below in its second coordinate. -/
theorem frameApprox_exists_low_of_target_low {L M A : Type*} [AddCommMonoid A] [Module ℂ A]
    {v : (L × ℤ) → M → A} {out : (L × ℤ) → M → A} {stride amp : ℤ}
    (hstride : stride ≠ 0) (hge : 1 ≤ stride) {κ : ℂ} (hκ : κ ≠ 0)
    (hinj : Function.Injective (fun p : L × ℤ => (p.1, stride * p.2 + amp)))
    (h : FourierCoefficientReindex (fun p : L × ℤ => (p.1, stride * p.2 + amp))
      (fun p m => κ • v p m) out)
    (hout : ∀ (l : L) (m : M), ∃ b : ℤ, ∀ k < b, out (l, k) m = 0) :
    ∀ (l : L) (m : M), ∃ low : ℤ, ∀ kk < low, v (l, kk) m = 0 := by
  intro l m
  obtain ⟨b, hb⟩ := hout l m
  refine ⟨min 0 (b - amp), fun kk hk => ?_⟩
  have hk0 : kk < 0 := lt_of_lt_of_le hk (min_le_left _ _)
  have hkb : kk < b - amp := lt_of_lt_of_le hk (min_le_right _ _)
  have hle : stride * kk ≤ kk := by
    have hprod : 0 ≤ (stride - 1) * (-kk) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [hprod]
  have hlt : stride * kk + amp < b := by omega
  exact frameApprox_smul_eq_zero_of_reindex_apply_eq_zero hinj hκ h (hb _ hlt)

/-- A polynomial family satisfying a weight equation with `-2 * k` in the second lattice
coordinate is bounded below in that coordinate. -/
theorem frameApprox_exists_low_of_weight_eq {L M : Type*} {F : Type} [TopologicalSpace F]
    {v : (L × ℤ) → M → Polynomial (OrdinaryCohomologyRing F ℂ)} {wt : L → ℤ} {B : M → ℤ} {w : ℤ}
    (h : ∀ (l : L) (kk : ℤ) (m : M) (k n : ℕ), ((v (l, kk) m).coeff k) n ≠ 0 →
      (n : ℤ) + 2 * (k : ℤ) + (wt l - 2 * kk) + B m = w) :
    ∀ (l : L) (m : M), ∃ low : ℤ, ∀ kk < low, v (l, kk) m = 0 := by
  intro l m
  refine ⟨-|wt l + B m - w|, fun kk hk => ?_⟩
  by_contra hvne
  have hex : ∃ k n : ℕ, ((v (l, kk) m).coeff k) n ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hvne
    apply Polynomial.ext_iff.mpr
    intro k
    exact DFinsupp.ext_iff.mpr fun n => by simp [hcon k n]
  obtain ⟨k, n, hkn⟩ := hex
  have heq := h (l) kk m k n hkn
  have h1 : -(wt l + B m - w) ≤ |wt l + B m - w| := neg_le_abs _
  have h2 : 0 ≤ |wt l + B m - w| := abs_nonneg _
  omega

/-- A reindexing along an injective exponent map is unique. -/
theorem frameApprox_reindex_unique_of_injective {D L M A : Type*} [AddCommMonoid A]
    {e : D → L} (hinj : Function.Injective e) {v : D → M → A} {o1 o2 : L → M → A}
    (h1 : FourierCoefficientReindex e v o1) (h2 : FourierCoefficientReindex e v o2) :
    o1 = o2 := by
  funext l m
  by_cases hl : ∃ d, e d = l
  · obtain ⟨d, rfl⟩ := hl
    rw [fourierCoefficientReindex_apply_of_injective h1 hinj d m,
      fourierCoefficientReindex_apply_of_injective h2 hinj d m]
  · rw [fourierCoefficientReindex_eq_zero h1 l m fun d hd => absurd ⟨d, hd⟩ hl,
      fourierCoefficientReindex_eq_zero h2 l m fun d hd => absurd ⟨d, hd⟩ hl]

/-- A nonzero value of a reindexed family comes from a nonzero source value over it. -/
theorem frameApprox_exists_of_reindex_ne_zero {D L M A : Type*} [AddCommMonoid A]
    {e : D → L} {v : D → M → A} {out : L → M → A}
    (h : FourierCoefficientReindex e v out) {l : L} {m : M} (hne : out l m ≠ 0) :
    ∃ d, e d = l ∧ v d m ≠ 0 := by
  by_contra hcon
  apply hne
  refine fourierCoefficientReindex_eq_zero h l m fun d hd => ?_
  by_contra hvne
  exact hcon ⟨d, hd, hvne⟩

/-- A chamber scalar action output vanishes at a repeated odd bulk variable. -/
theorem frameApprox_action_eq_zero_of_odd {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] {bulk : J → ℤ}
    {c : L → (J →₀ ℕ) → Polynomial ℂ} {v o : L → (J →₀ ℕ) → Polynomial H}
    (h : FourierChamberScalarAction bulk c v o) {l : L} {m : J →₀ ℕ}
    (hm : ∃ j, Odd (bulk j) ∧ 1 < m j) : o l m = 0 := by
  rw [((fourierChamberScalarAction_iff bulk c v o).mp h l m).2]
  refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
  obtain ⟨⟨a, m1⟩, ⟨b, m2⟩⟩ := t
  dsimp only
  split_ifs with hg
  · exfalso
    obtain ⟨j, hjodd, hjgt⟩ := hm
    exact absurd (hg.2.2 j hjodd) (not_le.mpr hjgt)
  · rfl

/-- A chamber scalar action output vanishes outside an additive allowed set when both the
scalar and the series vanish outside it. -/
theorem frameApprox_action_eq_zero_of_notMem {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] {bulk : J → ℤ} {allowed : Set L}
    (hadd : ∀ a b, a ∈ allowed → b ∈ allowed → a + b ∈ allowed)
    {c : L → (J →₀ ℕ) → Polynomial ℂ} {v o : L → (J →₀ ℕ) → Polynomial H}
    (h : FourierChamberScalarAction bulk c v o)
    (hc : ∀ a m, a ∉ allowed → c a m = 0) (hv : ∀ b m, b ∉ allowed → v b m = 0)
    {l : L} {m : J →₀ ℕ} (hl : l ∉ allowed) : o l m = 0 := by
  rw [((fourierChamberScalarAction_iff bulk c v o).mp h l m).2]
  refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
  obtain ⟨⟨a, m1⟩, ⟨b, m2⟩⟩ := t
  dsimp only
  split_ifs with hg
  · by_cases ha : a ∈ allowed
    · by_cases hb : b ∈ allowed
      · exact absurd hg.1 (fun hsum => hl (hsum ▸ hadd a b ha hb))
      · simp [hv b m2 hb]
    · simp [hc a m1 ha]
  · rfl

/-- The centre pole bound for a chamber scalar action output: when the scalar is supported in
second coordinate `0` and satisfies its weight equation, and the series satisfies its centre
weight equation, the output is bounded below in the second coordinate. -/
theorem frameApprox_action_exists_low_centre {Λ' J : Type} {F : Type} [AddCommGroup Λ'] [LinearOrder J]
    [TopologicalSpace F] {bulk : J → ℤ} {wt : Λ' → ℤ} (hwtadd : ∀ x y, wt (x + y) = wt x + wt y)
    {c : (Λ' × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {v o : (Λ' × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)}
    {Wc Wv : ℤ}
    (hact : FourierChamberScalarAction bulk c v o)
    (hc : ∀ (a : Λ' × ℤ) (m : J →₀ ℕ) (k : ℕ), (c a m).coeff k ≠ 0 →
      wt a.1 + m.sum (fun j e => (e : ℤ) * bulk j) + 2 * (k : ℤ) = Wc)
    (hc2 : ∀ (a : Λ' × ℤ) (m : J →₀ ℕ), c a m ≠ 0 → a.2 = 0)
    (hv : ∀ (b : Λ' × ℤ) (m : J →₀ ℕ) (k n : ℕ), ((v b m).coeff k) n ≠ 0 →
      (n : ℤ) + 2 * (k : ℤ) + (wt b.1 - 2 * b.2) +
        m.sum (fun j e => (e : ℤ) * bulk j) = Wv) :
    ∀ (l : Λ') (m : J →₀ ℕ), ∃ low : ℤ, ∀ kk < low, o (l, kk) m = 0 := by
  intro l m
  refine ⟨-|wt l + m.sum (fun j e => (e : ℤ) * bulk j) - (Wc + Wv)|, fun kk hk => ?_⟩
  rw [((fourierChamberScalarAction_iff bulk c v o).mp hact (l, kk) m).2]
  refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
  obtain ⟨⟨a, m1⟩, ⟨b, m2⟩⟩ := t
  dsimp only
  split_ifs with hg
  · by_cases hc0 : c a m1 = 0
    · simp [hc0]
    · by_cases hv0 : v b m2 = 0
      · simp [hv0]
      · exfalso
        obtain ⟨k1, hk1⟩ : ∃ k, (c a m1).coeff k ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact hc0 (Polynomial.ext_iff.mpr fun k => by simp [hcon k])
        obtain ⟨k2, n, hk2⟩ : ∃ k n : ℕ, ((v b m2).coeff k) n ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact hv0 (Polynomial.ext_iff.mpr fun k =>
            DFinsupp.ext_iff.mpr fun n => by simp [hcon k n])
        have e1 := hc a m1 k1 hk1
        have e2 := hv b m2 k2 n hk2
        have ha2 : a.2 = 0 := hc2 a m1 hc0
        have hsum1 : a.1 + b.1 = l := congrArg Prod.fst hg.1
        have hsum2 : a.2 + b.2 = kk := congrArg Prod.snd hg.1
        have hm : m1.sum (fun j e => (e : ℤ) * bulk j) +
            m2.sum (fun j e => (e : ℤ) * bulk j) =
            m.sum (fun j e => (e : ℤ) * bulk j) := by
          rw [← hg.2.1]
          exact (Finsupp.sum_add_index' (fun j => by simp)
            (fun j e1 e2 => by push_cast; ring)).symm
        have hwt : wt a.1 + wt b.1 = wt l := by rw [← hsum1]; exact (hwtadd a.1 b.1).symm
        have hb2 : b.2 = kk := by omega
        have h1 : -(wt l + m.sum (fun j e => (e : ℤ) * bulk j) - (Wc + Wv)) ≤
            |wt l + m.sum (fun j e => (e : ℤ) * bulk j) - (Wc + Wv)| := neg_le_abs _
        have h2 : 0 ≤ |wt l + m.sum (fun j e => (e : ℤ) * bulk j) - (Wc + Wv)| :=
          abs_nonneg _
        omega
  · rfl

end HodgeAtoms
