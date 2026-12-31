module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic

public section

open scoped Classical

namespace HodgeAtoms

/-- A sum over ordered pairs of homology classes, sorted by their numerical classes, is the same
sum sorted by the images of the pairs in another space. -/
theorem qrrFlowGRRSplittingSum {Q H K M : Type*} [AddCommMonoid M]
    (sp : Finset (Q × Q)) (R : Q → Finset H) (S : Finset (K × K)) (push : H × H → K × K)
    (p : H → H → Prop) [∀ u w, Decidable (p u w)] (f : H → H → M) (T : K × K → Finset (H × H))
    (unique : ∀ a ∈ sp, ∀ b ∈ sp, ∀ x : H × H, x.1 ∈ R a.1 → x.2 ∈ R a.2 → x.1 ∈ R b.1 →
      x.2 ∈ R b.2 → a = b)
    (maps : ∀ a ∈ sp, ∀ x : H × H, x.1 ∈ R a.1 → x.2 ∈ R a.2 → p x.1 x.2 → push x ∈ S)
    (hT : ∀ k x, x ∈ T k ↔ push x = k ∧ p x.1 x.2 ∧ ∃ a ∈ sp, x.1 ∈ R a.1 ∧ x.2 ∈ R a.2) :
    ∑ a ∈ sp, ∑ x ∈ R a.1, ∑ y ∈ R a.2, (if p x y then f x y else 0) =
      ∑ k ∈ S, ∑ x ∈ T k, f x.1 x.2 := by
  have h₁ : ∀ a ∈ sp, ∑ x ∈ R a.1, ∑ y ∈ R a.2, (if p x y then f x y else 0) =
      ∑ x ∈ (R a.1 ×ˢ R a.2).filter (fun x => p x.1 x.2), f x.1 x.2 := by
    intro a _
    rw [Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_congr rfl h₁, ← Finset.sum_biUnion, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, hT]
    constructor
    · rintro ⟨a, ha, ⟨h1, h2⟩, h3⟩
      exact ⟨push x, maps a ha x h1 h2 h3, rfl, h3, a, ha, h1, h2⟩
    · rintro ⟨k, _, _, h3, a, ha, h1, h2⟩
      exact ⟨a, ha, ⟨h1, h2⟩, h3⟩
  · intro k _ k' _ hkk
    refine Finset.disjoint_left.mpr fun x hx hx' => hkk ?_
    rw [← ((hT k x).1 hx).1, ((hT k' x).1 hx').1]
  · intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun x hx hx' => hab ?_
    simp only [Finset.mem_filter, Finset.mem_product] at hx hx'
    exact unique a ha b hb x hx.1.1 hx.1.2 hx'.1.1 hx'.1.2

/-- The sum over the splittings upstairs of operators applied to a moved class is the sum over the
splittings downstairs of the moved summands. -/
theorem qrrFlowGRRSplittingOperators {Q H K M : Type*} [AddCommMonoid M] [Module ℚ M]
    (P : Module.End ℚ M) (x : M)
    (sp : Finset (Q × Q)) (R : Q → Finset H) (S : Finset (K × K)) (push : H × H → K × K)
    (p : H → H → Prop) [∀ u w, Decidable (p u w)] (T : K × K → Finset (H × H))
    (unique : ∀ a ∈ sp, ∀ b ∈ sp, ∀ x : H × H, x.1 ∈ R a.1 → x.2 ∈ R a.2 → x.1 ∈ R b.1 →
      x.2 ∈ R b.2 → a = b)
    (maps : ∀ a ∈ sp, ∀ x : H × H, x.1 ∈ R a.1 → x.2 ∈ R a.2 → p x.1 x.2 → push x ∈ S)
    (hT : ∀ k x, x ∈ T k ↔ push x = k ∧ p x.1 x.2 ∧ ∃ a ∈ sp, x.1 ∈ R a.1 ∧ x.2 ∈ R a.2)
    (ok : K × K → Prop) [∀ k, Decidable (ok k)]
    (hok : ∀ a ∈ sp, ∀ x : H × H, x.1 ∈ R a.1 → x.2 ∈ R a.2 → p x.1 x.2 → ok (push x))
    (B : ∀ k, ok k → Module.End ℚ M) (hB : ∀ k h, Commute (B k h) P)
    (y : ∀ k, ok k → H × H → M) (hy : ∀ k h, B k h x = ∑ z ∈ T k, y k h z)
    (Y : H → H → M) (hY : ∀ u w h, Y u w = y (push (u, w)) h (u, w)) :
    ∑ k ∈ S, (if h : ok k then B k h (P x) else 0) =
      ∑ a ∈ sp, ∑ u ∈ R a.1, ∑ w ∈ R a.2, (if p u w then
        P (Y u w) else 0) := by
  rw [qrrFlowGRRSplittingSum sp R S push p
    (fun u w => P (Y u w)) T unique maps hT]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : ok k
  · rw [dite_eq_left h]
    have hc : B k h (P x) = P (B k h x) := LinearMap.congr_fun (hB k h).eq x
    rw [hc, hy, map_sum]
    refine Finset.sum_congr rfl fun z hz => congrArg P ?_
    obtain ⟨rfl, _⟩ := (hT k z).1 hz
    exact (hY z.1 z.2 h).symm
  · rw [dite_eq_right h]
    refine (Finset.sum_eq_zero fun z hz => ?_).symm
    obtain ⟨rfl, hp, a, ha, h1, h2⟩ := (hT k z).1 hz
    exact (h (hok a ha z h1 h2 hp)).elim

end HodgeAtoms
