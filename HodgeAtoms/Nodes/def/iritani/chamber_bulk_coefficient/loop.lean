module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.convolution
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.convergence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_trunc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.Tactic

public noncomputable section
open scoped Classical
open Topology
namespace HodgeAtoms.BlowupCoefficientRings

theorem chamber_positive_loop {L J I : Type} [AddCommGroup L] [LinearOrder J]
    (C : AddSubmonoid L) {deg : C →+ ℤ} {wt : C →+ ℝ}
    (e : J ≃ {a : ℕ // 0 < a}) (d : J → ℕ)
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) C deg wt (d ∘ e.symm))
    [TopologicalSpace (coneBulkCompletedAlgebra data)]
    {G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)}
    {P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)}
    {F : ℕ → Ideal (coneBulkCompletedAlgebra data)}
    (hG : IsActualConeBulkStructure data AlgEquiv.refl G P F)
    (hpos : ∀ c, c ≠ 0 → 0 < wt c) (hfin : ∀ B : ℝ, {c | wt c < B}.Finite)
    (hF : ∀ U ∈ 𝓝 (0 : coneBulkCompletedAlgebra data), ∃ n, (F n : Set _) ⊆ U)
    (w : ℤ) (degree : I → ℕ) (b : I → Prop)
    (v : ℕ → I → coneBulkCompletedAlgebra data)
    (hv : ∀ (n : ℕ) i, v n i ∈ G (w - degree i - 2 * (n : ℤ), 0 - (degree i : ZMod 2)))
    (hsmall : ∀ n i, chamberBulkCoefficient e d data (v n i) 0 0 =
      if n = 0 ∧ b i then 1 else 0)
    (hs : ∀ j, {p : ℕ × I | v p.1 p.2 ∉ F j}.Finite) :
    let u := fun (n : ℤ) i => if n < 0 then 0 else v n.toNat i
    ((∀ U ∈ 𝓝 (0 : coneBulkCompletedAlgebra data), {p : ℤ × I | u p.1 p.2 ∉ U}.Finite) ∧
      ∃ W : Finset (ℤ × ZMod 2), ∀ n i, u n i ∈
        ⨆ a ∈ W, G (a.1 - degree i - 2 * n, a.2 - degree i)) ∧
    (fun n i => if n < 0 then 0 else u n i) = u ∧
    (∀ n i, u n i ∈ G (w - degree i - 2 * n, 0 - (degree i : ZMod 2))) ∧
    ∀ n i, IsTopologicallyNilpotent (u n i - if n = 0 ∧ b i then 1 else 0) := by
  intro u
  have hu : ∀ n i, u n i ∈ G (w - degree i - 2 * n, 0 - (degree i : ZMod 2)) := by
    intro n i
    by_cases hn : n < 0
    · simpa only [u, ite_eq_left hn] using (G (w - degree i - 2 * n, 0 - (degree i : ZMod 2))).zero_mem
    simpa only [u, ite_eq_right hn, Int.toNat_of_nonneg (le_of_not_gt hn)] using hv n.toNat i
  refine ⟨⟨?_, ?_⟩, ?_, hu, ?_⟩
  · intro U hU
    obtain ⟨j,hj⟩ := hF U hU
    refine ((hs j).image (fun p => ((p.1 : ℤ),p.2))).subset ?_
    rintro ⟨n,i⟩ hn
    change u n i ∉ U at hn
    by_cases h : n < 0
    · exact (hn (by simpa only [u, ite_eq_left h] using hj (F j).zero_mem)).elim
    refine ⟨(n.toNat,i), fun hm => hn ?_, Prod.ext (Int.toNat_of_nonneg (le_of_not_gt h)) rfl⟩
    simpa only [u, ite_eq_right h] using hj hm
  · refine ⟨{(w,0)}, fun n i => ?_⟩
    simpa using hu n i
  · funext n i
    by_cases h : n < 0 <;> simp [u,h]
  · intro n i
    have hz (x : coneBulkCompletedAlgebra data) :
        chamberBulkCoefficient e d data x 0 0 = coneBulkCoefficient data 0 (0,∅) x := by
      simpa [bulkKoszulSign_pow_eq] using chamberBulkCoefficient_enumerated e d data x 0 (0,∅)
    apply chamber_topologicallyNilpotent e d C hpos hfin data hG hF
    rw [hz, map_sub, sub_eq_zero]
    by_cases h : n < 0
    · simp [u,h,ne_of_lt h]
    have he : n.toNat = 0 ↔ n = 0 := by omega
    rw [← hz, show u n i = v n.toNat i from ite_eq_right h, hsmall]
    simp only [he]
    split
    · exact (coneBulkCoefficient_one data).symm
    · exact (map_zero _).symm

end HodgeAtoms.BlowupCoefficientRings
