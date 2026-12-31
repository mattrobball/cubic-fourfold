module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.action_add
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api

public section

namespace HodgeAtoms

/-- One word in one target. The values `v' t` arise from frame values `v t` by the scalars `c t`,
the target elements `V t` are the frame values moved along `base`, and `out` is the sum of the
`v' t` moved along `base` and translated by `τ`. Then `out` is the sum of the actions on the `V t`
of the scalars `c t` moved along the translated exponent map `hc`. -/
@[blueprint "fourier_frame_target_word"]
theorem fourierFrameTarget_word {L T J H : Type} [AddCommMonoid L] [AddCommGroup T]
    [LinearOrder J] [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (base hc : L → T) (τ : T)
    (hbase : Function.Injective base) (hcinj : Function.Injective hc)
    (hadd : ∀ a b, hc a + base b = base (a + b) + τ) {K : ℕ}
    (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ) (c' : Fin K → T → (J →₀ ℕ) → Polynomial ℂ)
    (v v' : Fin K → L → (J →₀ ℕ) → Polynomial H) (V : Fin K → T → (J →₀ ℕ) → Polynomial H)
    (out : T → (J →₀ ℕ) → Polynomial H)
    (hact : ∀ t, FourierChamberScalarAction bulk (c t) (v t) (v' t))
    (hc' : ∀ t, FourierCoefficientReindex hc (c t) (c' t))
    (hV : ∀ t, FourierCoefficientReindex base (v t) (V t))
    (hout : FourierCoefficientReindex (fun l => base l + τ) (fun l m => ∑ t, v' t l m) out) :
    ∃ value : Fin K → T → (J →₀ ℕ) → Polynomial H,
      (∀ t, FourierChamberScalarAction bulk (c' t) (V t) (value t)) ∧ out = ∑ t, value t := by
  classical
  have hoinj : Function.Injective fun l => base l + τ := fun a b h => hbase (add_right_cancel h)
  choose value hvalue using fun t => fourierCoefficientReindex_exists_of_injective hoinj (v' t)
  refine ⟨value, fun t => fourierChamberScalarAction_reindex bulk hc base _ hcinj hbase hoinj hadd
    (c t) (c' t) (v t) (v' t) (V t) (value t) (hact t) (hc' t) (hV t) (hvalue t), ?_⟩
  funext p m
  rw [Finset.sum_apply, Finset.sum_apply]
  by_cases hp : ∃ l, base l + τ = p
  · obtain ⟨l, rfl⟩ := hp
    exact (fourierCoefficientReindex_apply_of_injective hout hoinj l m).trans
      (Finset.sum_congr rfl fun t _ =>
        (fourierCoefficientReindex_apply_of_injective (hvalue t) hoinj l m).symm)
  · rw [fourierCoefficientReindex_eq_zero hout p m fun d hd => absurd ⟨d, hd⟩ hp]
    exact (Finset.sum_eq_zero fun t _ =>
      fourierCoefficientReindex_eq_zero (hvalue t) p m fun d hd => absurd ⟨d, hd⟩ hp).symm

/-- A finite sum of words in one target. If every word is the sum of the actions of its own scalars
on the same frame elements, then the sum of the words is the sum of the actions of the summed
scalars. -/
@[blueprint "fourier_frame_target_sum"]
theorem fourierFrameTarget_sum {ι T J H : Type} [AddCommMonoid T] [LinearOrder J] [Ring H]
    [Algebra ℂ H] (bulk : J → ℤ) {K : ℕ} (s : Finset ι)
    (c : ι → Fin K → T → (J →₀ ℕ) → Polynomial ℂ) (V : Fin K → T → (J →₀ ℕ) → Polynomial H)
    (out : ι → T → (J →₀ ℕ) → Polynomial H)
    (h : ∀ i ∈ s, ∃ value : Fin K → T → (J →₀ ℕ) → Polynomial H,
      (∀ t, FourierChamberScalarAction bulk (c i t) (V t) (value t)) ∧ out i = ∑ t, value t) :
    ∃ value : Fin K → T → (J →₀ ℕ) → Polynomial H,
      (∀ t, FourierChamberScalarAction bulk (∑ i ∈ s, c i t) (V t) (value t)) ∧
        ∑ i ∈ s, out i = ∑ t, value t := by
  classical
  choose! value hact hsum using h
  have hzero : ∀ t, FourierChamberScalarAction bulk (0 : T → (J →₀ ℕ) → Polynomial ℂ) (V t) 0 := by
    intro t
    refine fourierChamberScalarAction_of_spec bulk 0 (V t) 0 ?_
    intro l m
    have hz : ∀ p : (T × (J →₀ ℕ)) × (T × (J →₀ ℕ)),
        (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
          bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            (((0 : T → (J →₀ ℕ) → Polynomial ℂ) p.1.1 p.1.2).map (algebraMap ℂ H) *
              V t p.2.1 p.2.2)
          else 0) = 0 := by
      intro p
      split_ifs <;> simp
    refine ⟨Set.finite_empty.subset
      (fun p hp => absurd (hz p) (Function.mem_support.mp hp)), ?_⟩
    rw [finsum_eq_zero_of_forall_eq_zero hz]
    rfl
  have key : ∀ (s : Finset ι) (t : Fin K),
      (∀ i ∈ s, FourierChamberScalarAction bulk (c i t) (V t) (value i t)) →
      FourierChamberScalarAction bulk (∑ i ∈ s, c i t) (V t) (∑ i ∈ s, value i t) := by
    intro s t
    induction s using Finset.induction with
    | empty => intro _; simpa using hzero t
    | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact fourierChamberScalarAction_add_scalar (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
  refine ⟨fun t => ∑ i ∈ s, value i t, fun t => key s t (fun i hi => hact i hi t), ?_⟩
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl hsum

end HodgeAtoms
