module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flag_sum
import TauCeti.Algebra.BigOperators.Group.List

public section
namespace HodgeAtoms

/-- Separate the central cotangent powers, including the output, from the
normal Euler and inverse arm cotangent factors. Free legs retain their power. -/
theorem bigJFixed_matching_power {R D : Type*} [Ring R] [AddCommMonoid D] {n : ℕ}
    (free : Finset (Fin n)) (k : Fin n → ℕ) (j : ℕ) (ψ : Fin (n+1) → R)
    (E : Fin n → R) (u d : Fin n → Rˣ) (m : Fin n → ℕ)
    (hn : ∀ i ∉ free, ψ i.castSucc ^ m i = 0)
    (he : ∀ i ∉ free, ∀ a, Commute (E i) (ψ a))
    (hu : ∀ i ∉ free, ∀ a, Commute (u i : R) (ψ a))
    (hd : ∀ i ∉ free, (d i : R) = -ψ i.castSucc - (u i : R)) (P : R →+ D) :
    P ((List.ofFn fun i => if i ∈ free then ψ i.castSucc ^ k i
        else E i * (↑((d i)⁻¹) : R)).prod * ψ (Fin.last n) ^ j) =
      ∑ᶠ t : Fin n → ℕ, P ((List.ofFn fun a =>
        ψ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k i then (1 : R) else 0)
          else (-1 : R) ^ (t i + 1) * E i * (↑(u i ^ (-(t i : ℤ) - 1)) : R)).prod) := by
  classical
  let b (i : Fin n) (l : ℕ) : R := if i ∈ free then (if l = k i then 1 else 0)
    else (-1 : R) ^ (l + 1) * E i * (↑(u i ^ (-(l : ℤ) - 1)) : R)
  let s (i : Fin n) := if i ∈ free then {k i} else Finset.range (m i)
  let f (i : Fin n) (l : ℕ) := ψ i.castSucc ^ l * b i l
  have hf : ∀ i l, l ∉ s i → f i l = 0 := by
    intro i l hl
    by_cases h : i ∈ free
    · simp [s, h] at hl
      simp [f, b, h, hl]
    · simp [s, h] at hl
      simp only [f, show ψ i.castSucc ^ l = 0 from
        pow_eq_zero_of_le hl (hn i h), zero_mul]
  have hc (i : Fin n) (l : ℕ) (a : Fin (n+1)) : Commute (b i l) (ψ a) := by
    by_cases h : i ∈ free
    · simp only [b, ite_eq_left h]
      split
      · exact Commute.one_left _
      · exact Commute.zero_left _
    · simp only [b, ite_eq_right h]
      exact (((Commute.neg_one_left _).pow_left _).mul_left (he i h a)).mul_left
        ((hu i h a).units_zpow_left _)
  have slot (i : Fin n) :
      (if i ∈ free then ψ i.castSucc ^ k i else E i * (↑((d i)⁻¹) : R)) =
        ∑ l ∈ s i, f i l := by
    by_cases h : i ∈ free
    · simp [s, f, b, h]
    have hi := bigJFixed_smoothing (u i) _ _ (hn i h) (hu i h i.castSucc).symm
    rw [← hd i h] at hi
    have inv := congrArg (fun a : R => a * (↑((d i)⁻¹) : R)) hi
    simp only [mul_assoc, Units.mul_inv, mul_one, one_mul] at inv
    simp only [s, ite_eq_right h]
    rw [← inv, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [f, b, ite_eq_right h]
    rw [neg_pow (ψ i.castSucc), pow_succ (-1 : R)]
    simp only [mul_neg, neg_mul, mul_one, mul_assoc]
    rw [← mul_assoc (E i) ((-1 : R) ^ l), ((Commute.neg_one_left (E i)).pow_left l).symm.eq,
      mul_assoc, ← mul_assoc (E i), ((he i h _).pow_right l).eq, mul_assoc,
      ← mul_assoc, ((Commute.neg_one_left (ψ i.castSucc ^ l)).pow_left l).eq, mul_assoc]
  let Q : R →+ D := {
    toFun := fun x => P (x * ψ (Fin.last n) ^ j)
    map_zero' := by simp
    map_add' := by intros; simp [add_mul] }
  simp_rw [slot]
  rw [show P ((List.ofFn fun i => ∑ l ∈ s i, f i l).prod * ψ (Fin.last n) ^ j) =
    Q (List.ofFn fun i => ∑ l ∈ s i, f i l).prod from rfl, bigJFixed_flag_sum s f hf]
  apply congrArg finsum
  funext t
  change P ((List.ofFn fun i => ψ i.castSucc ^ t i * b i (t i)).prod * _) = _
  rw [List.ofFn_eq_map, List.prod_map_mul_of_pairwise_commute
    (f := fun i : Fin n => ψ i.castSucc ^ t i) (g := fun i => b i (t i))
    (List.pairwise_of_forall fun i a => (hc i _ _).pow_right _)]
  have comm : Commute ((List.finRange n).map fun i => b i (t i)).prod (ψ (Fin.last n) ^ j) := by
    apply Commute.list_prod_left
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact (hc i _ _).pow_right _
  rw [mul_assoc, comm.eq, ← mul_assoc, List.ofFn_succ' (fun a =>
    ψ a ^ (Fin.snoc (α := fun _ => ℕ) t j a))]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.prod_append,
    List.prod_singleton, List.ofFn_eq_map, b]

end HodgeAtoms
