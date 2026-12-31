module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
public import TauCeti.Data.Finsupp.Interval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Finsupp.Basic

public section

namespace HodgeAtoms

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Split a signed-series subprofile sum into the loop and bulk antidiagonals. -/
theorem qdmSubprofileSum {R : Type*} [AddCommMonoid R]
    (I : WithBot J →₀ ℕ) (k : ℕ) (m : J →₀ ℕ)
    (hk : I ⊥ = k) (hm : ∀ j : J, I j = m j)
    (F : ↥(Finset.Iic I) → R) (G : ℕ × ℕ → (J →₀ ℕ) × (J →₀ ℕ) → R)
    (h : ∀ K : ↥(Finset.Iic I), ∀ p ∈ Finset.antidiagonal k, ∀ v ∈ Finset.antidiagonal m,
      K.1 ⊥ = p.1 → (I - K.1) ⊥ = p.2 →
      (∀ j : J, K.1 j = v.1 j) → (∀ j : J, (I - K.1) j = v.2 j) →
      F K = G p v) :
    ∑ K ∈ (Finset.Iic I).attach, F K =
      ∑ p ∈ Finset.antidiagonal k, ∑ v ∈ Finset.antidiagonal m, G p v := by
  classical
  let bulk (a : WithBot J →₀ ℕ) : J →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j : J => a j)
  let split (K : ↥(Finset.Iic I)) :=
    ((K.1 ⊥, (I - K.1) ⊥), (bulk K.1, bulk (I - K.1)))
  have mem (K : ↥(Finset.Iic I)) :
      split K ∈ Finset.antidiagonal k ×ˢ Finset.antidiagonal m := by
    have hl := Finset.mem_Iic.mp K.2
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      change K.1 ⊥ + (I - K.1) ⊥ = k
      rw [Finsupp.tsub_apply, Nat.add_sub_of_le (hl ⊥), hk]
    · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      ext j
      rw [Finsupp.add_apply]
      change K.1 j + (I - K.1) j = m j
      rw [Finsupp.tsub_apply, Nat.add_sub_of_le (hl j), hm]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun K _ => split K) (fun K _ => mem K) ?_ ?_ ?_
  · intro K _ L _ e
    apply Subtype.ext
    ext i
    cases i with
    | bot => exact congrArg (fun t => t.1.1) e
    | coe j => exact congrArg (fun t => t.2.1 j) e
  · rintro ⟨⟨a,b⟩,u,v⟩ ht
    obtain ⟨hp, hv⟩ := Finset.mem_product.mp ht
    have hab : a + b = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have huv : u + v = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    have he (j : J) : u j + v j = I j := by rw [hm, ← huv, Finsupp.add_apply]
    let K : WithBot J →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun i : WithBot J => Option.elim i a (fun j => u j))
    have hK : K ≤ I := by
      intro i
      cases i with
      | bot => change a ≤ I ⊥; omega
      | coe j => change u j ≤ I j; have := he j; omega
    refine ⟨⟨K, Finset.mem_Iic.mpr hK⟩, Finset.mem_attach _ _, ?_⟩
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
    · change (I - K) ⊥ = b
      rw [Finsupp.tsub_apply]
      change I ⊥ - a = b
      omega
    · ext j
      rfl
    · ext j
      change (I - K) j = v j
      rw [Finsupp.tsub_apply]
      change I j - u j = v j
      have := he j
      omega
  · intro K _
    obtain ⟨hp, hv⟩ := Finset.mem_product.mp (mem K)
    exact h K _ hp _ hv rfl rfl (fun _ => rfl) (fun _ => rfl)

omit [LinearOrder J] in
/-- The extra coordinate has weight two. -/
theorem qdmLoopWeight (d : J → ℤ) (I : WithBot J →₀ ℕ) (k : ℕ) (m : J →₀ ℕ)
    (hk : I ⊥ = k) (hm : ∀ j : J, I j = m j) :
    Finsupp.weight (fun j : WithBot J => Option.elim j 2 d) I =
      2 * (k : ℤ) + Finsupp.weight d m := by
  have split (f : WithBot J → ℤ) : ∑ i, f i = f ⊥ + ∑ j : J, f j :=
    Fintype.sum_option f
  rw [Finsupp.weight_eq_sum, split, Finsupp.weight_eq_sum]
  change I ⊥ • (2 : ℤ) + ∑ j : J, I j • d j = _
  simp only [hk, hm, nsmul_eq_mul, mul_comm (k : ℤ)]

/-- The even z index gives no crossings in the signed product. -/
theorem qdmLoopCrossSign (deg : J → ℕ) (A B : WithBot J →₀ ℕ) (a b : J →₀ ℕ)
    (ha : ∀ j : J, A j = a j) (hb : ∀ j : J, B j = b j) :
    let ε : WithBot J → ZMod 2 := fun i => Option.elim i 0 (fun j => (deg j : ZMod 2))
    (-1 : ℤ) ^ (∑ i : WithBot J, ∑ j : WithBot J,
      if j < i then (ε i).val * (ε j).val * A i * B j else 0) =
    bulkKoszulSign (fun i => if decide (Odd (deg i)) then 1 else 0)
      ((a.toMultiset.sort ++ b.toMultiset.sort).get) := by
  intro ε
  have split (f : WithBot J → ℕ) : ∑ i, f i = f ⊥ + ∑ j : J, f j :=
    Fintype.sum_option f
  have hz : ε ⊥ = 0 := rfl
  have hc (i : J) : (ε i).val = if Odd (deg i) then 1 else 0 := by
    change (deg i : ZMod 2).val = _
    simp only [ZMod.val_natCast, Nat.odd_iff]
    split <;> omega
  rw [bulkQDETRRCrossSign]
  apply congrArg (fun n : ℕ => (-1 : ℤ) ^ n)
  rw [split, Finsupp.sum_fintype _ _ (by intros; simp)]
  simp only [hz, ZMod.val_zero, zero_mul, ite_self, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [split, Finsupp.sum_fintype _ _ (by intros; simp), Finset.mul_sum]
  simp only [hz, ZMod.val_zero, mul_zero, zero_mul, ite_self, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp only [WithBot.coe_lt_coe, hc, ha, hb]
  by_cases hi : Odd (deg i) <;> by_cases hj : Odd (deg j) <;>
    by_cases hji : j < i <;> simp [hi, hj, hji]

end HodgeAtoms
