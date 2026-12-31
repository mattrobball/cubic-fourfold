module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_complete
import Mathlib.Topology.Algebra.OpenSubgroup
public noncomputable section
open Filter
open scoped Topology
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Pos" => {a : ℕ // 0 < a}
variable {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d)
    {N : ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))

local notation "Chart" => ↥(chartSubalgebra tgt e bound hb0 hsup)
local notation "Gr" => chartSubalgebraGrading tgt e bound hb0 hsup

/-- Local finiteness at each coefficient gives an unconditional homogeneous
sum in the chart. Each coefficient stabilizes on the finite partial sums. -/
theorem chartSubalgebra_homogeneous_sum
    [UniformSpace Chart] [IsUniformAddGroup Chart] [IsTopologicalRing Chart] [T2Space Chart]
    (δ : ℝ) (hδ : 0 < δ) (I : ℕ → Ideal Chart)
    (hI : ∀ n (x : Chart), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
      (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (hB : (𝓝 (0 : Chart)).HasBasis (fun _ => True) (fun n => (I n : Set Chart)))
    (hfin : ∀ B : ℝ, {i |
      i ∈ chartAllowed (dseq := d) (degC := degC) e bound hb0 hsup ∧
        chartIndexWeight wt e bound i < B}.Finite)
    (w : ℤ × ZMod 2) (hc : IsComplete (Gr w : Set Chart))
    {D : Type} (f : D → Chart) (hg : ∀ a, f a ∈ Gr w)
    (hf : ∀ i, {a | chartCoeffHom tgt i (f a : ↥tgt.algebra) ≠ 0}.Finite) :
    ∃ x ∈ Gr w, HasSum f x ∧ ∀ i, ∃ s : Finset D, ∀ t, s ⊆ t →
      chartCoeffHom tgt i (x : ↥tgt.algebra) =
        chartCoeffHom tgt i ((∑ a ∈ t, f a : Chart) : ↥tgt.algebra) := by
  classical
  let _ : NonarchimedeanRing Chart := {
    is_nonarchimedean := by
      intro U hU
      obtain ⟨n, _, hn⟩ := hB.mem_iff.mp hU
      exact ⟨⟨(I n).toAddSubgroup, (I n).toAddSubgroup.isOpen_of_mem_nhds
        (hB.mem_of_mem (i := n) trivial)⟩, hn⟩ }
  have ht : Tendsto f cofinite (𝓝 0) := by
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨n, _, hn⟩ := hB.mem_iff.mp hV
    apply mem_cofinite.mpr
    apply ((hfin ((n : ℝ) * δ)).biUnion (fun i _ => hf i)).subset
    intro a ha
    by_contra h
    apply ha
    apply hn
    apply (hI n (f a)).mpr
    intro i hi
    apply le_of_not_gt
    intro hlt
    exact h (Set.mem_iUnion₂.mpr ⟨i,
      ⟨(mem_chartSubalgebra_iff tgt e bound hb0 hsup _).mp (f a).property i hi, hlt⟩, hi⟩)
  have hC := NonarchimedeanAddGroup.cauchySeq_sum_of_tendsto_cofinite_zero ht
  have hmem : ∀ s : Finset D, ∑ a ∈ s, f a ∈ Gr w :=
    fun s => (Gr w).sum_mem (fun a _ => hg a)
  obtain ⟨x, hx, hs⟩ := hc _ hC (by
    rw [le_principal_iff, mem_map]
    exact mem_of_superset univ_mem fun s _ => hmem s)
  refine ⟨x, hx, hs, ?_⟩
  intro i
  obtain ⟨n, hn⟩ := exists_nat_gt (chartIndexWeight wt e bound i / δ)
  have hlim : Tendsto (fun s : Finset D => ∑ a ∈ s, f a) atTop (𝓝 x) := hs
  have hdiff : Tendsto (fun s : Finset D => x - ∑ a ∈ s, f a) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := x)).sub hlim
  have hev : ∀ᶠ s : Finset D in atTop, x - ∑ a ∈ s, f a ∈ I n :=
    hdiff (hB.mem_of_mem (i := n) trivial)
  obtain ⟨s, hst⟩ := eventually_atTop.mp hev
  refine ⟨s, ?_⟩
  intro t ht'
  have hz : chartCoeffHom tgt i ((x - ∑ a ∈ t, f a : Chart) : ↥tgt.algebra) = 0 := by
    by_contra hne
    exact (not_lt_of_ge ((hI n _).mp (hst t ht') i hne)) ((div_lt_iff₀ hδ).mp hn)
  rw [Subalgebra.coe_sub, map_sub, sub_eq_zero] at hz
  exact hz

/-- The chart bidegree can be checked on nonzero coefficients. -/
theorem chart_mem_grading_of_support (x : ↥tgt.algebra) (w : ℤ × ZMod 2)
    (hx : ∀ i, chartCoeffHom tgt i x ≠ 0 → chartIndexDegree degC i = w) :
    x ∈ (chartAmbientStructure tgt).1 w := by
  classical
  let G := (chartAmbientStructure tgt).1
  letI : GradedRing G := (chartAmbientStructure tgt).2.1
  let y : G w := DirectSum.decompose G x w
  have heq : x = y.val := by
    apply sub_eq_zero.mp
    apply chartCoeffHom_separation tgt
    intro i
    rw [map_sub, sub_eq_zero]
    by_cases hi : chartIndexDegree degC i = w
    · have he := chartCoeffHom_decompose_single tgt (chartAmbientStructure_actual tgt) x i
      rw [hi] at he
      exact he
    · rw [chartCoeffHom_eq_zero_of_mem_grading_ne tgt (chartAmbientStructure_actual tgt)
        y.property hi]
      exact of_not_not (fun hn => hi (hx i hn))
  exact heq.symm ▸ y.property

/-- The odd homogeneous pieces have zero square in the ambient complex algebra. -/
theorem chart_odd_square_zero (w : ℤ) (x : Chart) (hx : x ∈ Gr (w, 1)) :
    (x : ↥tgt.algebra) * (x : ↥tgt.algebra) = 0 := by
  letI : GradedRing (chartAmbientStructure tgt).1 := (chartAmbientStructure tgt).2.1
  let hSCA := (chartAmbientStructure tgt).2.2.1
  have ha : (x : ↥tgt.algebra) ∈ hSCA.toSupercommutativeRing.grading (w, 1) := by
    rw [← hSCA.grading_eq_ringGrading]
    exact (mem_chartSubalgebraGrading_iff tgt e bound hb0 hsup _ _).mp hx
  have he : (x : ↥tgt.algebra) * (x : ↥tgt.algebra) =
      -((x : ↥tgt.algebra) * (x : ↥tgt.algebra)) := by
    simpa using hSCA.toSupercommutativeRing.supercomm ha ha
  have hz : (2 : ℂ) • ((x : ↥tgt.algebra) * (x : ↥tgt.algebra)) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end HodgeAtoms
