module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import TauCeti.RingTheory.NovikovSeries.Topology
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.filtration
import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import Mathlib.Tactic

public noncomputable section
open scoped Classical
open Filter Topology TauCeti
namespace HodgeAtoms.BlowupCoefficientRings

variable {M : Type} [AddCommMonoid M] {deg : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) M deg wt d)
local notation "Idx" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
variable (hfin : ∀ B : ℝ, {c | wt c < B}.Finite)
    {G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)} {P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)} {F : ℕ → Ideal (coneBulkCompletedAlgebra data)}
    (hG : IsActualConeBulkStructure data AlgEquiv.refl G P F)

include hfin hG in
theorem chamber_curve_series (w : ℤ) (a : M → ℂ) (ha : ∀ c, a c ≠ 0 → deg c = w) :
    ∃ x ∈ G (w,0), ∀ c (ν : Idx), coneBulkCoefficient data c ν x =
      if ν = (0,∅) then a c else 0 := by
  let ι : Empty ↪ {a : ℕ // 0 < a} := ⟨Empty.elim, fun i => nomatch i⟩
  obtain ⟨x,hx,hg,_,hc⟩ := coneBulkSeries_exists hfin data hG
    (δ := fun _ => 0) ι (fun i => nomatch i) w 0 (fun c _ => a c) (by
      intro c m _ h
      have hm : m = 0 := Subsingleton.elim _ _
      simp [hm, ha c h, TauCeti.trivialGrading_zero])
  refine ⟨x,hg,?_⟩
  intro c ν
  split_ifs with h
  · subst ν
    have hz : (∅ : Finset {a : ℕ // 0 < a}).subtype (fun j => Odd (d j)) = ∅ := by
      ext
      simp
    simpa [hz] using hc c 0 (fun i => nomatch i)
  · apply (mem_finiteConeBulkCompletion data _ x).mp hx c ν
    by_cases he : ν.1 = 0
    · have ho : ν.2 ≠ ∅ := fun ho => h (Prod.ext he ho)
      obtain ⟨j,hj⟩ := Finset.ne_empty_iff_nonempty.mp ho
      exact Or.inr ⟨j,hj,by simp⟩
    · obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr he
      exact Or.inl ⟨j,hj,by simp⟩

theorem chamber_curve_series_mul [Finset.HasAntidiagonal M]
    (x y : (coneBulkCompletedAlgebra data)) (a b : NovikovSeries ℂ M wt)
    (hx : ∀ c (ν : Idx), coneBulkCoefficient data c ν x = if ν = (0,∅) then a.coeff c else 0)
    (hy : ∀ c (ν : Idx), coneBulkCoefficient data c ν y = if ν = (0,∅) then b.coeff c else 0)
    (c : M) (ν : Idx) :
    coneBulkCoefficient data c ν (x*y) = if ν = (0,∅) then (a*b).coeff c else 0 := by
  rw [coneBulkCoefficient_mul]
  split_ifs with h
  · subst ν
    rw [NovikovSeries.coeff_mul_eq_sum (s := Finset.antidiagonal c)
      (fun _ hp => Finset.mem_antidiagonal.mp hp)
      (fun _ _ he _ _ => Finset.mem_antidiagonal.mpr he)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (0,0)]
    · simp [hx, hy, oddMonomialSign_empty_left]
    · intro q _ hq
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hx, hy]
      split_ifs with h₁ h₂
      · have hu : q.1 = 0 := congrArg Prod.fst h₁
        have hv : q.2 = 0 := congrArg Prod.fst h₂
        exact (hq (Prod.ext hu hv)).elim
      all_goals simp
    · exact fun hq => absurd (Finset.mem_antidiagonal.mpr (zero_add _)) hq
  · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q hq =>
      Finset.sum_eq_zero fun s _ => ?_
    rw [hx, hy]
    split_ifs with h₁ h₂
    · have hu : q.1 = 0 := congrArg Prod.fst h₁
      have hv : q.2 = 0 := congrArg Prod.fst h₂
      have hs : s = ∅ := congrArg Prod.snd h₁
      have ht : ν.2 \ s = ∅ := congrArg Prod.snd h₂
      exact absurd (Prod.ext (by simpa [hu,hv] using (Finset.mem_antidiagonal.mp hq).symm)
        (by simpa [hs] using ht)) h
    all_goals simp

include hfin hG in
theorem exists_chamber_curve_map [Finset.HasAntidiagonal M]
    [TopologicalSpace (coneBulkCompletedAlgebra data)] [ContinuousAdd (coneBulkCompletedAlgebra data)] (hF : ∀ U ∈ 𝓝 (0 : (coneBulkCompletedAlgebra data)), ∃ n, (F n : Set (coneBulkCompletedAlgebra data)) ⊆ U)
    (B : Subalgebra ℂ (NovikovSeries ℂ M wt))
    (hB : ∀ a : B, (deg '' a.val.support).Finite) :
    ∃ κ : B →ₐ[ℂ] (coneBulkCompletedAlgebra data), Continuous κ ∧
      (∀ w (a : B), (∀ c, a.val.coeff c ≠ 0 → deg c = w) → κ a ∈ G (w,0)) ∧
      ∀ (a : B) c (ν : Idx), coneBulkCoefficient data c ν (κ a) =
        if ν = (0,∅) then a.val.coeff c else 0 := by
  have hext : ∀ x y : (coneBulkCompletedAlgebra data), (∀ c ν, coneBulkCoefficient data c ν x =
      coneBulkCoefficient data c ν y) → x = y := by
    intro x y h
    apply sub_eq_zero.mp
    refine coneBulkCoefficient_separation data (x-y) fun c ν => ?_
    rw [map_sub, h, sub_self]
  have hex : ∀ a : B, ∃ x : (coneBulkCompletedAlgebra data), ∀ c (ν : Idx), coneBulkCoefficient data c ν x =
      if ν = (0,∅) then a.val.coeff c else 0 := by
    intro a
    have hpart := fun w : ℤ => chamber_curve_series data hfin hG w
      (fun c => if deg c = w then a.val.coeff c else 0)
      (fun c hc => Classical.byContradiction fun hn => hc (ite_eq_right hn))
    choose z hzg hz using hpart
    refine ⟨∑ w ∈ (hB a).toFinset, z w, ?_⟩
    intro c ν
    rw [map_sum]
    simp only [hz]
    by_cases hν : ν = (0,∅)
    · simp only [ite_eq_left hν]
      rw [Finset.sum_eq_single (deg c)]
      · simp
      · exact fun w _ hw => ite_eq_right (Ne.symm hw)
      · intro hn
        have hzero : a.val.coeff c = 0 := Classical.byContradiction fun h =>
          hn ((hB a).mem_toFinset.mpr ⟨c,NovikovSeries.mem_support.mpr h,rfl⟩)
        simp [hzero]
    · simp [hν]
  choose k hk using hex
  let r : B →+* (coneBulkCompletedAlgebra data) :=
    { toFun := k
      map_zero' := by
        refine hext _ _ fun c ν => ?_
        rw [hk, map_zero]
        simp
      map_one' := by
        refine hext _ _ fun c ν => ?_
        rw [hk, coneBulkCoefficient_one_eq_ite]
        change (if ν = (0,∅) then (1 : NovikovSeries ℂ M wt).coeff c else 0) = _
        rw [NovikovSeries.coeff_one]
        by_cases h : ν = (0,∅) <;> simp [h]
      map_add' := by
        intro a b
        refine hext _ _ fun c ν => ?_
        rw [map_add, hk, hk, hk]
        change (if ν = (0,∅) then (a.val + b.val).coeff c else 0) = _
        rw [NovikovSeries.coeff_add]
        split_ifs <;> simp
      map_mul' := by
        intro a b
        refine hext _ _ fun c ν => ?_
        rw [hk]
        exact (chamber_curve_series_mul data (k a) (k b) a.val b.val (hk a) (hk b) c ν).symm }
  have hsm : ∀ (u : ℂ) (a : B), r (u • a) = u • r a := by
    intro u a
    refine hext (k (u • a)) (u • k a) fun c ν => ?_
    rw [map_smul, hk (u • a), hk a]
    change (if ν = (0,∅) then (u • a.val).coeff c else 0) = _
    rw [NovikovSeries.coeff_smul]
    split_ifs <;> simp
  let κ : B →ₐ[ℂ] (coneBulkCompletedAlgebra data) := AlgHom.mk' r hsm
  refine ⟨κ, ?_, ?_, hk⟩
  · refine continuous_iff_continuousAt.mpr fun a => ?_
    have hl : Tendsto (fun b : B => k b - k a) (𝓝 a) (𝓝 0) := by
      refine tendsto_zero_of_coneBulkCoefficient data hfin AlgEquiv.refl G P F hG hF
        (fun b : B => k b - k a) ?_
      intro c ν
      have hlim : Tendsto (fun b : B => b.val) (𝓝 a) (𝓝 a.val) :=
        continuous_subtypeVal.tendsto a
      filter_upwards [(NovikovSeries.tendsto_nhds_iff.mp hlim) (wt c + 1)] with b hb
      change coneBulkCoefficient data c ν (k b - k a) = 0
      rw [map_sub, hk b, hk a, hb c (lt_add_one _), sub_self]
    change Tendsto k (𝓝 a) (𝓝 (k a))
    simpa only [sub_add_cancel, zero_add] using hl.add_const (k a)
  · intro w a ha
    obtain ⟨x,hx,hcoeff⟩ := chamber_curve_series data hfin hG w a.val.coeff ha
    have he : k a = x := hext _ _ fun c ν => (hk a c ν).trans (hcoeff c ν).symm
    change k a ∈ G (w,0)
    rwa [he]

end HodgeAtoms.BlowupCoefficientRings
