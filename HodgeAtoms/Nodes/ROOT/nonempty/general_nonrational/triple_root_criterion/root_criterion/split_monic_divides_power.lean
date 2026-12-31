module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
A monic polynomial over an algebraically closed field divides a power of another
polynomial precisely when every root of the monic factor is a root of the base.
-/

public section

open Multiset Polynomial

/-- Let `K` be an algebraically closed field, `G` a monic polynomial over `K` of
degree `m`, and `H` any polynomial over `K`. Then `G` divides `H ^ m` in `K[X]`
if and only if every root of `G` in `K` is a root of `H`. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_criterion.root_criterion.split_monic_divides_power"]
theorem HodgeAtoms.split_monic_divides_power
    {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ} {G H : K[X]}
    (hG : G.Monic) (hdeg : G.natDegree = m) :
    G ∣ H ^ m ↔ ∀ r : K, G.IsRoot r → H.IsRoot r := by
  constructor
  · intro hdiv r hr
    have hzero : (H.eval r) ^ m = 0 := by
      rw [← eval_pow]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hdiv hr
    exact eq_zero_of_pow_eq_zero hzero
  · intro hroots
    classical
    -- `H ^ m = 0` only when `m ≠ 0` and `H = 0`; every polynomial divides zero.
    -- Otherwise each root multiplicity of `G` is at most `m = natDegree G`.
    by_cases hpow : H ^ m = 0
    · rw [hpow]
      exact dvd_zero G
    · rw [IsAlgClosed.dvd_iff_roots_le_roots hG.ne_zero hpow, roots_pow, le_iff_count]
      intro a
      rw [count_nsmul, count_roots, count_roots]
      by_cases ha : G.IsRoot a
      · have hHa : H.IsRoot a := hroots a ha
        have hH : H ≠ 0 := by
          rintro rfl
          have hm0 : m = 0 := by
            by_contra hm
            exact hpow (zero_pow hm)
          have hG1 : G = 1 := hG.natDegree_eq_zero.mp (hdeg.trans hm0)
          rw [hG1, IsRoot, eval_one] at ha
          exact one_ne_zero ha
        have hpos : 0 < H.rootMultiplicity a := (rootMultiplicity_pos hH).2 hHa
        have hle : G.rootMultiplicity a ≤ m := by
          calc
            G.rootMultiplicity a = G.roots.count a := (count_roots G).symm
            _ ≤ G.roots.card := count_le_card a G.roots
            _ ≤ G.natDegree := card_roots' G
            _ = m := hdeg
        calc
          G.rootMultiplicity a ≤ m := hle
          _ = m * 1 := (mul_one m).symm
          _ ≤ m * H.rootMultiplicity a :=
            Nat.mul_le_mul_left m (Nat.succ_le_of_lt hpos)
      · rw [rootMultiplicity_eq_zero ha]
        exact Nat.zero_le _
