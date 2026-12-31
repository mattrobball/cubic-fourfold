module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pairing_abstract
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.convolution

public section
namespace HodgeAtoms

local notation "Idx" => {n : ℕ // 0 < n}
local notation "Ev[" d "]" => {a : Idx // Even (d a)}
local notation "Od[" d "]" => {a : Idx // Odd (d a)}
local notation "BI[" d "]" => ((Ev[d] →₀ ℕ) × Finset Od[d])

variable (d : Idx → ℕ)

/-- The right word contributes exactly one parity involution per odd label. -/
theorem bulkIndexExponent_countP (m : BI[d]) :
    (bulkIndexExponent (d := d) m).toMultiset.toList.countP
      (fun a => decide (Odd (d a))) = m.2.card := by
  classical
  rw [← Multiset.coe_countP, Multiset.coe_toList, bulkQDETRRCountPToMultiset,
    Finsupp.sum, ← Finset.sum_filter]
  symm
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_bij (fun a _ => a.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
      rw [bulkIndexExponent_apply_odd d m a, ite_eq_left ha]
      decide), a.property⟩
  · intro a ha
    obtain ⟨ha, ho⟩ := Finset.mem_filter.mp ha
    refine ⟨⟨a, ho⟩, ?_, rfl⟩
    have hn := Finsupp.mem_support_iff.mp ha
    rw [bulkIndexExponent_apply_odd d m ⟨a, ho⟩] at hn
    by_contra h
    exact hn (ite_eq_right h)
  · intro a ha
    rw [bulkIndexExponent_apply_odd d m a, ite_eq_left ha]

/-- Reindex the even split and odd subset by the ordinary exponent antidiagonal. -/
theorem sum_bulkIndexExponent_split {B : Type*} [AddCommMonoid B] (m : BI[d])
    (F : (Idx →₀ ℕ) → (Idx →₀ ℕ) → B) :
    (∑ p ∈ Finset.antidiagonal m.1, ∑ s ∈ m.2.powerset,
      F (bulkIndexExponent (d := d) (p.1, m.2 \ s))
        (bulkIndexExponent (d := d) (p.2, s))) =
    ∑ u ∈ Finset.antidiagonal (bulkIndexExponent (d := d) m), F u.1 u.2 := by
  classical
  have hinj : Function.Injective (bulkIndexExponent (d := d)) := by
    intro a b h
    apply Prod.ext
    · ext i
      rw [← bulkIndexExponent_apply_even d a i, ← bulkIndexExponent_apply_even d b i, h]
    · ext i
      have e := congrArg (fun v : Idx →₀ ℕ => v i.val) h
      simp only [bulkIndexExponent_apply_odd] at e
      by_cases ha : i ∈ a.2 <;> by_cases hb : i ∈ b.2 <;> simp [ha, hb] at e ⊢
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ =>
    (bulkIndexExponent (d := d) (x.1.1, m.2 \ x.2),
      bulkIndexExponent (d := d) (x.1.2, x.2))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨hp, hs⟩ := Finset.mem_product.mp hx
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr ((seidelBulkSplit_iff d (x.1.1, m.2 \ x.2) (x.1.2, x.2) m).mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mp hp, Finset.disjoint_left.mpr
        (fun _ ha hb => (Finset.mem_sdiff.mp ha).2 hb),
        Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hs)⟩)
  · intro x _ y _ h
    have h₁ := hinj (congrArg Prod.fst h)
    have h₂ := hinj (congrArg Prod.snd h)
    exact Prod.ext (Prod.ext (Prod.mk.inj h₁).1 (Prod.mk.inj h₂).1) (Prod.mk.inj h₂).2
  · rintro ⟨u,v⟩ huv
    have he : u + v = bulkIndexExponent (d := d) m := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    let p := (u.subtypeDomain (fun a => Even (d a)), v.subtypeDomain (fun a => Even (d a)))
    let s := v.support.subtype (fun a => Odd (d a))
    have oddEq (i : Od[d]) : u i.val + v i.val = if i ∈ m.2 then 1 else 0 := by
      rw [← Finsupp.add_apply, he, bulkIndexExponent_apply_odd d m i]
    have hs (i : Od[d]) : i ∈ s ↔ v i.val ≠ 0 :=
      Finset.mem_subtype.trans Finsupp.mem_support_iff
    refine ⟨(p,s), Finset.mem_product.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,
      Finset.mem_powerset.mpr ?_⟩, ?_⟩
    · change p.1 + p.2 = m.1
      ext i
      simp only [p, Finsupp.add_apply, Finsupp.subtypeDomain_apply]
      rw [← Finsupp.add_apply, he, bulkIndexExponent_apply_even d m i]
    · intro i hi
      have hv := (hs i).mp hi
      by_contra hn
      have h := oddEq i
      rw [ite_eq_right hn] at h
      omega
    · change (bulkIndexExponent (d := d) (p.1, m.2 \ s),
        bulkIndexExponent (d := d) (p.2, s)) = (u,v)
      apply Prod.ext <;> apply Finsupp.ext <;> intro a <;> rcases Nat.even_or_odd (d a) with ha | ha
      · rw [bulkIndexExponent_apply_even d _ ⟨a, ha⟩]
        exact Finsupp.subtypeDomain_apply
      · let i : Od[d] := ⟨a, ha⟩
        rw [bulkIndexExponent_apply_odd d _ i]
        change (if i ∈ m.2 \ s then 1 else 0) = u i.val
        simp only [Finset.mem_sdiff, hs]
        have h := oddEq i
        by_cases hm : i ∈ m.2 <;> by_cases hv : v i.val = 0 <;>
          simp [hm, hv] at h ⊢ <;> omega
      · rw [bulkIndexExponent_apply_even d _ ⟨a, ha⟩]
        exact Finsupp.subtypeDomain_apply
      · let i : Od[d] := ⟨a, ha⟩
        rw [bulkIndexExponent_apply_odd d _ i]
        change (if i ∈ s then 1 else 0) = v i.val
        simp only [hs]
        have h := oddEq i
        split_ifs at h ⊢ <;> omega

/-- Express the localized pairing convolution in the word convention of
coefficientwise unitarity, retaining both the permutation and parity signs. -/
theorem bulkPairingConvolution_antidiagonal
    {A L : Type} [CommRing A] [AddCommGroup L] [Module A L] [Module ℂ L]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (Q : L →ₗ[A] L →ₗ[A] A) (par flip : L →ₗ[ℂ] L)
    (f g : M → (Idx →₀ ℕ) → L) (q : M) (m : BI[d]) :
    bulkPairingConvolution d Q par flip
      (fun e a => f e (bulkIndexExponent (d := d) a))
      (fun e a => g e (bulkIndexExponent (d := d) a)) q m =
    ∑ e ∈ Finset.antidiagonal q, ∑ u ∈ Finset.antidiagonal (bulkIndexExponent (d := d) m),
      bulkKoszulSign (fun i => if decide (Odd (d i)) then 1 else 0)
        ((u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get) •
      Q ((par ^ (u.2.toMultiset.toList.countP fun i => decide (Odd (d i)))) (f e.1 u.1))
        (flip (g e.2 u.2)) := by
  classical
  have hodd : ∀ i, Odd (if decide (Odd (d i)) then (1 : ℤ) else 0) ↔ Odd (d i : ℤ) := by
    intro i
    by_cases h : Odd (d i) <;> simp [h, Int.odd_natCast]
  rw [bulkPairingConvolution_def]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sum_bulkIndexExponent_split d m (fun a b =>
    bulkKoszulSign (fun i => if decide (Odd (d i)) then 1 else 0)
      ((a.toMultiset.sort (· ≤ ·) ++ b.toMultiset.sort (· ≤ ·)).get) •
    Q ((par ^ (b.toMultiset.toList.countP fun i => decide (Odd (d i)))) (f e.1 a))
      (flip (g e.2 b)))]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
  rw [bulkKoszulSign_congr_odd hodd, seidelBulkSplit_koszulSign, bulkIndexExponent_countP]

end HodgeAtoms
