module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_displacement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_flow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_displacement.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph.germ_evaluation.api
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_ordinary_potential.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.two_unstable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_word_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.qrr_correlator_flow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.geometric_untwisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.admissible_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_parity
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.empty.api
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.map_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Ring

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses
   numericalTangentFirstChernDegree)
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum BigOperators Topology Filter

namespace HodgeAtoms.QRR

/-- Every successor stage ideal of the QRR ring filtration is a neighbourhood of `0`. -/
theorem qrrRingFiltration_succ_mem_nhds_zero
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ) (n : ℕ) :
    letI := qrrRingUniformSpace F 𝒜 pos degx
    ((qrrRingFiltration F 𝒜 pos degx (n + 1) : Ideal (variableRing F 𝒜 pos degx)) :
      Set (variableRing F 𝒜 pos degx)) ∈ nhds (0 : variableRing F 𝒜 pos degx) := by
  let := qrrRingUniformSpace F 𝒜 pos degx
  let q := polyQuotientData (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
  have htop : (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace =
      ⨅ m : ℕ, TopologicalSpace.induced
        (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
          (q.quotientTower w).limπ m (degreewiseCompletionComponent q x w)) ⊥ := by
    rw [qrrRingUniformSpace_toTopologicalSpace]
    rfl
  have hnhds0 : 𝓝 (0 : variableRing F 𝒜 pos degx) =
      ⨅ m : ℕ, 𝓟 ((fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ m (degreewiseCompletionComponent q x w)) ⁻¹' {0}) := by
    have h0 : 𝓝 (0 : variableRing F 𝒜 pos degx) =
        @nhds _ (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace 0 := rfl
    rw [h0, htop, nhds_iInf]
    refine iInf_congr fun m => ?_
    let : TopologicalSpace (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op m))) := ⊥
    rw [nhds_induced]
    have : DiscreteTopology (∀ w : ℤ, ((q.quotientTower w).obj (Opposite.op m))) := ⟨rfl⟩
    have hD0 : (fun w : ℤ => (q.quotientTower w).limπ m
        (degreewiseCompletionComponent q (0 : variableRing F 𝒜 pos degx) w)) = 0 := by
      funext w
      show (q.quotientTower w).limπ m (degreewiseCompletionComponent q 0 w) = 0
      have hc0 : degreewiseCompletionComponent q (0 : variableRing F 𝒜 pos degx) w = 0 := rfl
      rw [hc0]
      exact LinearMap.map_zero _
    rw [hD0, nhds_discrete, Filter.comap_pure]
  have hset : ((qrrRingFiltration F 𝒜 pos degx (n + 1) : Ideal (variableRing F 𝒜 pos degx)) :
        Set (variableRing F 𝒜 pos degx)) =
      (fun (x : variableRing F 𝒜 pos degx) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
    rw [mem_qrrRingFiltration_succ F 𝒜 pos degx, stageProjection_eq_zero_iff_limπ]
    exact ⟨fun h => funext h, fun h w => congrFun h w⟩
  rw [hnhds0, hset]
  exact Filter.mem_iInf_of_mem n (Filter.mem_principal_self _)

/-- A family in a single bidegree of `variableRing` whose projection to every stage has finite
support is summable, and its stage-`n` projection is the finite sum over any finset containing its
stage-`n` support. -/
theorem stageProjection_tsum_of_homogeneous
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)
    {ι : Type*} (g : ι → variableRing F 𝒜 pos degx)
    (wp : ℤ × ZMod 2)
    (hgr : ∀ i, g i ∈ (qrrRingSupercommutative F 𝒜 pos degx).grading wp)
    (hfin : ∀ k : ℕ, {i : ι | stageProjection (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos k (g i) ≠ 0}.Finite)
    (n : ℕ) (M : Finset ι)
    (hM : ∀ i, stageProjection (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n (g i) ≠ 0 → i ∈ M) :
    letI := qrrRingUniformSpace F 𝒜 pos degx
    stageProjection (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n (∑' i, g i) =
    ∑ i ∈ M, stageProjection (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n (g i) := by
  let := qrrRingSupercommutative F 𝒜 pos degx
  let := qrrRingUniformSpace F 𝒜 pos degx
  let := qrrRingIsUniformAddGroup F 𝒜 pos degx
  let := qrrRingIsTopologicalRing F 𝒜 pos degx
  classical
  have hCauchy : Cauchy (Filter.map (fun s : Finset ι => ∑ i ∈ s, g i) Filter.atTop) := by
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
    refine ⟨inferInstance, ?_⟩
    rw [Filter.tendsto_def]
    intro U hU
    obtain ⟨N, hNU⟩ := (qrrRing_topologyConditions F 𝒜 pos degx).2 U hU
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · refine Filter.mem_of_superset Filter.univ_mem fun p _ => hNU ?_
      rw [qrrRingFiltration_zero F 𝒜 pos degx]
      trivial
    · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      let s₀ : Finset ι := (hfin k).toFinset
      have hmem : {s : Finset ι | s₀ ⊆ s} ∈ (Filter.atTop : Filter (Finset ι)) :=
        Filter.mem_atTop s₀
      refine Filter.mem_of_superset (Filter.prod_mem_prod hmem hmem) fun p hp => hNU ?_
      dsimp only
      rw [SetLike.mem_coe, mem_qrrRingFiltration_succ F 𝒜 pos degx, map_sub, map_sum, map_sum]
      have hsub : ∀ s : Finset ι, s₀ ⊆ s →
          ∑ i ∈ s, stageProjection (novikovDegree F)
            (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos k (g i) =
          ∑ i ∈ s₀, stageProjection (novikovDegree F)
            (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos k (g i) := by
        intro s hs
        symm
        refine Finset.sum_subset hs fun i _ hi => ?_
        by_contra hne
        exact hi ((Set.Finite.mem_toFinset (hfin k)).mpr hne)
      rw [hsub p.1 hp.1, hsub p.2 hp.2, sub_self]
  have hle : Filter.map (fun s : Finset ι => ∑ i ∈ s, g i) Filter.atTop ≤
      𝓟 (SupercommutativeRing.grading (A := variableRing F 𝒜 pos degx) wp :
        Set (variableRing F 𝒜 pos degx)) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.mem_of_superset Filter.univ_mem fun s _ => ?_
    exact sum_mem fun i _ => hgr i
  obtain ⟨a, _, ha⟩ := (qrrRing_completeSeparated F 𝒜 pos degx).1 wp _ hCauchy hle
  have hsum : HasSum g (∑' i, g i) := Summable.hasSum ⟨a, ha⟩
  have hnhds_a : (fun x : variableRing F 𝒜 pos degx => x - ∑' i, g i) ⁻¹'
      ((qrrRingFiltration F 𝒜 pos degx (n + 1) : Ideal (variableRing F 𝒜 pos degx)) :
        Set (variableRing F 𝒜 pos degx)) ∈ nhds (∑' i, g i) := by
    have hcont : Continuous (fun x : variableRing F 𝒜 pos degx => x - ∑' i, g i) :=
      continuous_id.sub continuous_const
    have h0 : (∑' i, g i) - (∑' i, g i) = 0 := sub_self _
    exact hcont.continuousAt.preimage_mem_nhds (by
      rw [h0]; exact qrrRingFiltration_succ_mem_nhds_zero F 𝒜 pos degx n)
  have hev := Filter.tendsto_def.mp hsum _ hnhds_a
  obtain ⟨s₁, hs₁⟩ := Filter.mem_atTop_sets.mp hev
  have hdiff : (∑ i ∈ s₁ ∪ M, g i) - (∑' i, g i) ∈ qrrRingFiltration F 𝒜 pos degx (n + 1) :=
    hs₁ (s₁ ∪ M) Finset.subset_union_left
  rw [mem_qrrRingFiltration_succ F 𝒜 pos degx, map_sub, sub_eq_zero] at hdiff
  rw [← hdiff, map_sum]
  symm
  refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
  by_contra hne
  exact hi (hM i hne)

/-- Every nonzero curve-class coefficient of `complexOrdinaryNovikovPotential` at exponent `m`
has actual Novikov grading determined by `m`, and forces the total cohomology degree of `m` to be
even. -/
theorem complexOrdinaryNovikovPotential_degree_and_parity
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F))
    (deg : Fin L → ℕ) (cls : ∀ i, cohomologyPart F (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart F) (deg i) (cls i))
    (m : (ℕ ×ₗ Fin L) →₀ ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
    (hd : (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
      (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
      (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
      (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m).val.coeff d ≠ 0) :
    letI := smoothOfRelativeDimension_dim F
    novikov_ring.actualNovikovGrading F.over (TopologicalSpace.dim F.over.left) d =
      m.sum (fun j c => (c : ℤ) * ((deg (ofLex j).2 : ℤ) + 2 * ((ofLex j).1 : ℤ))) -
        2 * (TopologicalSpace.dim F.over.left : ℤ) - 2 * (m.sum fun _ c => (c : ℤ)) + 6 ∧
    Even (m.sum fun j c => c * deg (ofLex j).2) := by
  classical
  let := smoothOfRelativeDimension_dim F
  let : IsProper (F.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper F.over.hom)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left) (F.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left) F.over.hom)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left) F.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left) F.over.hom)
  rw [complexOrdinaryNovikovPotential_coeff] at hd
  obtain ⟨w, hw, heval⟩ :=
    exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero _ m _ hd
  have hcorr : complexDescendantCorrelator F w.length (fun i => (ofLex (w.get i)).1) d
      (fun i => φ (ofLex (w.get i)).2) ≠ 0 := by
    by_cases hsmall : d = 0 ∧ w.length < 3
    · simp only [hsmall, and_self, ite_true] at heval
      exact absurd rfl heval
    · simp only [hsmall, ite_false] at heval
      intro h0
      exact heval (by rw [h0, mul_zero])
  have hp : w.Perm m.toMultiset.toList := List.mem_permutations.mp (List.mem_toFinset.mp hw)
  have heq : ((∑ i, deg (ofLex (w.get i)).2 : ℕ) : ℤ) =
      2 * ((TopologicalSpace.dim F.over.left : ℤ) +
        numericalTangentFirstChernDegree (k := ℂ) (X := F.over.left)
          (TopologicalSpace.dim F.over.left) d +
        (w.length : ℤ) - 3 - ∑ i, ((ofLex (w.get i)).1 : ℤ)) := by
    by_contra hdeg
    have hzero := complexDescendantCorrelator_eq_zero_of_rational_homogeneous_vanishing
      F w.length (fun i => (ofLex (w.get i)).1) d (fun i => deg (ofLex (w.get i)).2)
      (fun a => descendantCorrelators_eq_zero_of_homogeneous_degree
        F (TopologicalSpace.dim F.over.left) w.length (fun i => (ofLex (w.get i)).1) d
        (fun i => deg (ofLex (w.get i)).2) a hdeg)
      (fun i => cls (ofLex (w.get i)).2)
    apply hcorr
    have htup : (fun i => φ (ofLex (w.get i)).2) =
        (fun i => DirectSum.of _ (deg (ofLex (w.get i)).2) (cls (ofLex (w.get i)).2)) :=
      funext fun i => hcls (ofLex (w.get i)).2
    rw [htup]
    exact hzero
  have hsum_list : ∀ {α : Type} [AddCommMonoid α] (f : (ℕ ×ₗ Fin L) → α),
      (∑ i, f (w.get i)) = m.sum (fun j c => c • f j) := by
    intro α _ f
    rw [← List.sum_ofFn]
    simp only [List.get_eq_getElem]
    rw [List.ofFn_getElem_eq_map, (hp.map f).sum_eq]
    have hms : (m.toMultiset.toList.map f).sum = (m.toMultiset.map f).sum := by
      conv_rhs => rw [← Multiset.coe_toList (s := m.toMultiset)]
      rfl
    rw [hms, Finsupp.toMultiset_apply, Finsupp.sum]
    have hms_sum : ∀ (s : Finset (ℕ ×ₗ Fin L)),
        ((∑ j ∈ s, m j • ({j} : Multiset (ℕ ×ₗ Fin L))).map f).sum =
          ∑ j ∈ s, m j • f j := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, Multiset.map_add, Multiset.sum_add, ih,
          Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton]
    exact hms_sum m.support
  have hdeg_nat : (∑ i, deg (ofLex (w.get i)).2) = m.sum (fun j c => c * deg (ofLex j).2) := by
    simpa [smul_eq_mul] using hsum_list (fun j => deg (ofLex j).2)
  have hpow_int : (∑ i, ((ofLex (w.get i)).1 : ℤ)) =
      m.sum (fun j c => (c : ℤ) * ((ofLex j).1 : ℤ)) := by
    simpa [nsmul_eq_mul] using hsum_list (fun j => ((ofLex j).1 : ℤ))
  have hlen_int : (w.length : ℤ) = m.sum (fun _ c => (c : ℤ)) := by
    have h1 : (w.length : ℤ) = ∑ _i : Fin w.length, (1 : ℤ) := by simp
    rw [h1]
    simpa [nsmul_eq_mul, mul_one] using hsum_list (fun _ => (1 : ℤ))
  have hdeg_int : ((∑ i, deg (ofLex (w.get i)).2 : ℕ) : ℤ) =
      m.sum (fun j c => (c : ℤ) * (deg (ofLex j).2 : ℤ)) := by
    rw [hdeg_nat, Finsupp.sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
  have hsum_combine : m.sum (fun j c => (c : ℤ) * (deg (ofLex j).2 : ℤ)) +
        2 * m.sum (fun j c => (c : ℤ) * ((ofLex j).1 : ℤ)) =
      m.sum (fun j c => (c : ℤ) * ((deg (ofLex j).2 : ℤ) + 2 * ((ofLex j).1 : ℤ))) := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hNov := actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree
    F.over (TopologicalSpace.dim F.over.left) d
  constructor
  · rw [hNov]
    omega
  · rw [← hdeg_nat]
    rw [Nat.even_iff]
    omega

/-- Helper 1: Every monomial term in the `germEvaluation` of the `t_q^a`-left-derivative of the
ordinary descendant potential lies in the single bidegree `(deg a + 2q - 2 dim F + 4, deg a)`. -/
private theorem ordinaryJFunction_germEval_term_grading
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F))
    (deg : Fin L → ℕ) (cls : ∀ i, cohomologyPart F (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart F) (deg i) (cls i))
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs)
    (q : ℕ) (a : Fin L) (m : (ℕ ×ₗ Fin L) →₀ ℕ) :
    letI := smoothOfRelativeDimension_dim F
    letI := qrrRingSupercommutative F 𝒜 pos degx
    ((m.support.sort (· ≤ ·)).map fun j =>
        ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t (ofLex j).1 (ofLex j).2 ^ m j).prod *
      coordinateLeftDerivative (fun j => (deg (ofLex j).2 : ℤ)) (toLex (q, a))
        (fun m' => qrrNovikovExtension F 𝒜 h𝒜 pos degx
          (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
            (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
            (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
            (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m')) m ∈
      (qrrRingSupercommutative F 𝒜 pos degx).grading
        ((deg a : ℤ) + 2 * (q : ℤ) - 2 * (TopologicalSpace.dim F.over.left : ℤ) + 4,
         (deg a : ZMod 2)) := by
  classical
  let := smoothOfRelativeDimension_dim F
  let := qrrRingSupercommutative F 𝒜 pos degx
  let τ := ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t
  let Fpot : ((ℕ ×ₗ Fin L) →₀ ℕ) → variableRing F 𝒜 pos degx := fun m' =>
    qrrNovikovExtension F 𝒜 h𝒜 pos degx
      (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
        (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
        (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
        (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m')
  let i₀ : ℕ ×ₗ Fin L := toLex (q, a)
  let degI : (ℕ ×ₗ Fin L) → ℤ := fun j => (deg (ofLex j).2 : ℤ)
  rw [coordinateLeftDerivative_apply]
  let m' := m + Finsupp.single i₀ (1 : ℕ)
  by_cases hpar : Even (m'.sum fun j c => c * deg (ofLex j).2)
  · have hτ_list : ∀ (l : List (ℕ ×ₗ Fin L)),
        (l.map fun j => τ (ofLex j).1 (ofLex j).2 ^ m j).prod ∈
          qrrRingGrading F 𝒜 pos degx
            ((l.map fun j => (m j : ℤ) * (2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))).sum,
             -((l.map fun j => (m j : ZMod 2) * (deg (ofLex j).2 : ZMod 2)).sum)) := by
      intro l
      induction l with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.sum_nil, neg_zero]
        exact qrrRingGrading_one_mem F 𝒜 pos degx
      | cons j l ih =>
        have hpow : ∀ c : ℕ, τ (ofLex j).1 (ofLex j).2 ^ c ∈
            qrrRingGrading F 𝒜 pos degx
              ((c : ℤ) * (2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)),
               -((c : ZMod 2) * (deg (ofLex j).2 : ZMod 2))) := by
          intro c
          induction c with
          | zero =>
            simp only [pow_zero, Nat.cast_zero, zero_mul, neg_zero]
            exact qrrRingGrading_one_mem F 𝒜 pos degx
          | succ c ihc =>
            rw [pow_succ]
            have h1 := ordinaryJFunction_jet_grading F 𝒜 h𝒜 pos hpos degx φ deg hφ t
              (ofLex j).1 (ofLex j).2
            rw [qrrRingSupercommutative_grading] at h1
            have hmul := qrrRingGrading_mul_mem F 𝒜 pos degx ihc h1
            convert hmul using 2
            ext
            · dsimp only [Prod.fst_add]; push_cast; ring
            · dsimp only [Prod.snd_add]; push_cast; ring
        rw [List.map_cons (f := fun j => τ (ofLex j).1 (ofLex j).2 ^ m j), List.prod_cons]
        have hmul := qrrRingGrading_mul_mem F 𝒜 pos degx (hpow (m j)) ih
        convert hmul using 2
        ext
        · dsimp only [Prod.fst_add]; simp
        · dsimp only [Prod.snd_add]; simp; ring
    have hτ_mem := hτ_list (m.support.sort (· ≤ ·))
    have hsort_sum : ∀ {α : Type} [AddCommMonoid α] (f : (ℕ ×ₗ Fin L) → α),
        ((m.support.sort (· ≤ ·)).map f).sum = ∑ j ∈ m.support, f j := by
      intro α _ f
      rw [((Finset.sort_perm_toList m.support (· ≤ ·)).map f).sum_eq, Finset.sum_map_toList]
    rw [hsort_sum, hsort_sum] at hτ_mem
    let wF : ℤ := m'.sum (fun j c => (c : ℤ) * ((deg (ofLex j).2 : ℤ) + 2 * ((ofLex j).1 : ℤ))) -
      2 * (TopologicalSpace.dim F.over.left : ℤ) - 2 * (m'.sum fun _ c => (c : ℤ)) + 6
    have hF_mem : Fpot m' ∈ qrrRingGrading F 𝒜 pos degx (wF, 0) := by
      rw [← qrrRingSupercommutative_grading]
      exact qrrNovikovExtension_grading F 𝒜 h𝒜 pos degx wF _ fun d hd =>
        (complexOrdinaryNovikovPotential_degree_and_parity F 𝒜 h𝒜 φ deg cls hcls m' d hd).1
    have hsmul_mem : fourierLeftBulkCoefficient degI i₀ m • Fpot m' ∈
        qrrRingGrading F 𝒜 pos degx (wF, 0) :=
      zsmul_mem hF_mem _
    have hmul := qrrRingGrading_mul_mem F 𝒜 pos degx hτ_mem hsmul_mem
    rw [qrrRingSupercommutative_grading]
    convert hmul using 2
    have hm'_sum : ∀ (f : (ℕ ×ₗ Fin L) → ℤ),
        m'.sum (fun j c => (c : ℤ) * f j) =
          (∑ j ∈ m.support, (m j : ℤ) * f j) + f i₀ := by
      intro f
      have hlin : m'.sum (fun j c => (c : ℤ) * f j) =
          m.sum (fun j c => (c : ℤ) * f j) +
            (Finsupp.single i₀ (1 : ℕ)).sum (fun j c => (c : ℤ) * f j) :=
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
      rw [hlin, Finsupp.sum_single_index (by simp)]
      simp [Finsupp.sum]
    ext
    · dsimp only [Prod.fst_add, wF]
      have h1 := hm'_sum (fun j => (deg (ofLex j).2 : ℤ) + 2 * ((ofLex j).1 : ℤ))
      have h2 := hm'_sum (fun _ => (1 : ℤ))
      simp only [mul_one] at h2
      rw [h1, h2]
      have hcomb : (∑ j ∈ m.support, (m j : ℤ) * (2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))) +
          (∑ j ∈ m.support, (m j : ℤ) * ((deg (ofLex j).2 : ℤ) + 2 * ((ofLex j).1 : ℤ))) -
          2 * (∑ j ∈ m.support, (m j : ℤ)) = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun j _ => by ring
      dsimp only [i₀, ofLex_toLex]
      linarith
    · dsimp only [Prod.snd_add]
      rw [add_zero]
      have hpar_eq : m'.sum (fun j c => c * deg (ofLex j).2) =
          (∑ j ∈ m.support, m j * deg (ofLex j).2) + deg a := by
        have hlin : m'.sum (fun j c => c * deg (ofLex j).2) =
            m.sum (fun j c => c * deg (ofLex j).2) +
              (Finsupp.single i₀ (1 : ℕ)).sum (fun j c => c * deg (ofLex j).2) :=
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)
        rw [hlin, Finsupp.sum_single_index (by simp)]
        simp [Finsupp.sum, i₀]
      have heven_zmod : ((m'.sum fun j c => c * deg (ofLex j).2 : ℕ) : ZMod 2) = 0 := by
        obtain ⟨r, hr⟩ := hpar
        rw [hr]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [← two_mul, h2, zero_mul]
      rw [hpar_eq, Nat.cast_add, Nat.cast_sum] at heven_zmod
      have hcast_sum : (∑ x ∈ m.support, ((m x * deg (ofLex x).2 : ℕ) : ZMod 2)) =
          ∑ j ∈ m.support, (m j : ZMod 2) * (deg (ofLex j).2 : ZMod 2) := by
        refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
      rw [hcast_sum] at heven_zmod
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact heven_zmod
  · have hF0 : Fpot m' = 0 := by
      have hr0 : complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
          (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
          (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
          (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m' = 0 := by
        apply Subtype.ext
        ext d
        by_contra hd
        exact hpar (complexOrdinaryNovikovPotential_degree_and_parity F 𝒜 h𝒜 φ deg cls hcls m' d hd).2
      simp only [Fpot, hr0, map_zero]
    have hzero : ((m.support.sort (· ≤ ·)).map fun j => τ (ofLex j).1 (ofLex j).2 ^ m j).prod *
        (fourierLeftBulkCoefficient degI i₀ m • Fpot m') = 0 := by
      rw [hF0, smul_zero, mul_zero]
    exact hzero.symm ▸ zero_mem _

/-- Helper 2: At every stage `k`, only finitely many monomials `m` contribute to the `germEvaluation`,
and at stage `n` every contributing monomial lies in the bounded-degree, bounded-mode finset `MB`. -/
private theorem ordinaryJFunction_germEval_term_finite
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F))
    (deg : Fin L → ℕ) (cls : ∀ i, cohomologyPart F (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart F) (deg i) (cls i))
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs)
    (n q : ℕ) (a : Fin L) (Dn : Finset (effectiveNumericalCurveClasses F.over.hom))
    (hDn : ∀ d, d ∈ Dn ↔ energyOnEffectiveNumericalClasses F.over.hom 𝒜 d < (n : ℝ) + 1)
    (B : ℕ)
    (hB : ∀ m, m ≤ 3 * (n + 1) → ∀ d ∈ Dn, ∀ u ks, B ≤ ∑ i, ks i →
      complexDescendantCorrelator F (m + 1) ks d u = 0) :
    letI := smoothOfRelativeDimension_dim F
    let ωF := energyOnEffectiveNumericalClasses F.over.hom 𝒜
    let τ := ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t
    let g : ((ℕ ×ₗ Fin L) →₀ ℕ) → variableRing F 𝒜 pos degx := fun m =>
      ((m.support.sort (· ≤ ·)).map fun j => τ (ofLex j).1 (ofLex j).2 ^ m j).prod *
        coordinateLeftDerivative (fun j => (deg (ofLex j).2 : ℤ)) (toLex (q, a))
          (fun m' => qrrNovikovExtension F 𝒜 h𝒜 pos degx
            (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
              (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
              (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
              (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m')) m
    let ι : (Fin B ×ₗ Fin L) → (ℕ ×ₗ Fin L) := fun p => toLex (((ofLex p).1 : ℕ), (ofLex p).2)
    let degM : ℕ → Finset ((Fin B ×ₗ Fin L) →₀ ℕ) := fun r =>
      (Finset.univ : Finset (Fin r → Fin B ×ₗ Fin L)).image
        (fun w => ∑ i : Fin r, Finsupp.single (w i) 1)
    let MB : Finset ((ℕ ×ₗ Fin L) →₀ ℕ) :=
      (Finset.range (3 * (n + 1) + 1)).biUnion fun r => (degM r).image (Finsupp.mapDomain ι)
    (∀ k : ℕ, {m : (ℕ ×ₗ Fin L) →₀ ℕ |
      stageProjection (novikovDegree F) ωF degx pos k (g m) ≠ 0}.Finite) ∧
    (∀ m : (ℕ ×ₗ Fin L) →₀ ℕ,
      stageProjection (novikovDegree F) ωF degx pos n (g m) ≠ 0 → m ∈ MB) := by
  classical
  let := smoothOfRelativeDimension_dim F
  let := qrrRingSupercommutative F 𝒜 pos degx
  let := qrrRingUniformSpace F 𝒜 pos degx
  let := qrrRingIsUniformAddGroup F 𝒜 pos degx
  let := qrrRingIsTopologicalRing F 𝒜 pos degx
  let ωF := energyOnEffectiveNumericalClasses F.over.hom 𝒜
  let τ := ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t
  let i₀ : ℕ ×ₗ Fin L := toLex (q, a)
  let Fpot : ((ℕ ×ₗ Fin L) →₀ ℕ) → variableRing F 𝒜 pos degx := fun m' =>
    qrrNovikovExtension F 𝒜 h𝒜 pos degx
      (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
        (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
        (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
        (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m')
  let g : ((ℕ ×ₗ Fin L) →₀ ℕ) → variableRing F 𝒜 pos degx := fun m =>
    ((m.support.sort (· ≤ ·)).map fun j => τ (ofLex j).1 (ofLex j).2 ^ m j).prod *
      coordinateLeftDerivative (fun j => (deg (ofLex j).2 : ℤ)) i₀ Fpot m
  let ι : (Fin B ×ₗ Fin L) → (ℕ ×ₗ Fin L) := fun p => toLex (((ofLex p).1 : ℕ), (ofLex p).2)
  have ht_adm := (mem_admissibleInputs_iff F 𝒜 h𝒜 pos hpos degx t.1).mp t.2
  have hstage_τ : ∀ (k r : ℕ) (b : Fin L),
      stageProjection (novikovDegree F) ωF degx pos k (τ r b) =
        loopCoord ωF degx pos φ k (r : ℤ) b (t.1.1 k) := fun k r b => by
    dsimp only [τ]
    rw [ordinaryJFunction_jet_apply]
    exact (stageProjection_qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ t.1 k (r : ℤ) b).trans
      (loopCoord_def ωF degx pos φ k (r : ℤ) b (t.1.1 k)).symm
  have hprod_stage : ∀ (k : ℕ) (m : (ℕ ×ₗ Fin L) →₀ ℕ),
      stageProjection (novikovDegree F) ωF degx pos k
        (((m.support.sort (· ≤ ·)).map fun j => τ (ofLex j).1 (ofLex j).2 ^ m j).prod) =
      ((m.support.sort (· ≤ ·)).map fun j =>
        loopCoord ωF degx pos φ k ((ofLex j).1 : ℤ) (ofLex j).2 (t.1.1 k) ^ m j).prod := by
    intro k m
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, map_pow, hstage_τ]
  have hprod_zero_of_large : ∀ (k : ℕ) (m : (ℕ ×ₗ Fin L) →₀ ℕ),
      3 * (k + 1) ≤ m.sum (fun _ c => c) →
      stageProjection (novikovDegree F) ωF degx pos k
        (((m.support.sort (· ≤ ·)).map fun j => τ (ofLex j).1 (ofLex j).2 ^ m j).prod) = 0 := by
    intro k m hm
    rw [hprod_stage, monomialListProd_eq_sorted
      (fun j => loopCoord ωF degx pos φ k ((ofLex j).1 : ℤ) (ofLex j).2 (t.1.1 k)) m]
    have hlen : 3 * (k + 1) ≤ ((m.toMultiset.sort (· ≤ ·)).map
        (fun j => loopCoord ωF degx pos φ k ((ofLex j).1 : ℤ) (ofLex j).2 (t.1.1 k))).length := by
      rw [List.length_map, Multiset.length_sort, Finsupp.card_toMultiset]
      exact hm
    refine stageSmall_prod (ω := ωF) (degx := degx) (pos := pos)
      (fun d e => map_add _ d e) (ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜).1 k _ hlen ?_
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact (input_coordinates F (novikovDegree F) ωF degx pos φ t.1 ht_adm k).1 _ _
  have hcor_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (d : effectiveNumericalCurveClasses F.structureMap)
      (k₁ : Fin n₁ → ℕ) (k₂ : Fin n₂ → ℕ) (u₁ : Fin n₁ → CohomologyRing F)
      (u₂ : Fin n₂ → CohomologyRing F),
      (∀ i, k₁ (Fin.cast h.symm i) = k₂ i) →
      (∀ i, u₁ (Fin.cast h.symm i) = u₂ i) →
      complexDescendantCorrelator F n₁ k₁ d u₁ = complexDescendantCorrelator F n₂ k₂ d u₂ := by
    intro n₁ n₂ h d k₁ k₂ u₁ u₂ hk hu
    subst h
    have hk' : k₁ = k₂ := funext hk
    have hu' : u₁ = u₂ := funext hu
    subst hk'; subst hu'; rfl
  constructor
  · intro k
    have hτfin : {j : ℕ × Fin L |
        stageProjection (novikovDegree F) ωF degx pos k (τ j.1 j.2) ≠ 0}.Finite := by
      have h1 := ordinaryJFunction_jet_finite F 𝒜 h𝒜 pos hpos degx φ deg hφ t
        ((qrrRingFiltration F 𝒜 pos degx (k + 1) : Ideal (variableRing F 𝒜 pos degx)) :
          Set (variableRing F 𝒜 pos degx))
        (qrrRingFiltration_succ_mem_nhds_zero F 𝒜 pos degx k)
      refine h1.subset fun j hj => ?_
      change τ j.1 j.2 ∉ qrrRingFiltration F 𝒜 pos degx (k + 1)
      rw [mem_qrrRingFiltration_succ F 𝒜 pos degx]
      exact hj
    let Sk : Finset (ℕ ×ₗ Fin L) := hτfin.toFinset.image toLex
    let K : ℕ := 3 * (k + 1)
    have hbox : Set.Finite {m : (ℕ ×ₗ Fin L) →₀ ℕ | m.support ⊆ Sk ∧ ∀ j ∈ Sk, m j < K} := by
      refine Set.Finite.of_finite_image (f := fun m : (ℕ ×ₗ Fin L) →₀ ℕ =>
          fun j : Sk => (⟨min (m j.1) K, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (K + 1)))
        (Set.toFinite _) ?_
      intro m₁ hm₁ m₂ hm₂ heq
      apply Finsupp.ext
      intro j
      by_cases hj : j ∈ Sk
      · have h1 := congrArg Fin.val (congrFun heq ⟨j, hj⟩)
        dsimp only at h1
        rw [min_eq_left (hm₁.2 j hj).le, min_eq_left (hm₂.2 j hj).le] at h1
        exact h1
      · have h1 : m₁ j = 0 := Finsupp.notMem_support_iff.mp fun h => hj (hm₁.1 h)
        have h2 : m₂ j = 0 := Finsupp.notMem_support_iff.mp fun h => hj (hm₂.1 h)
        rw [h1, h2]
    refine hbox.subset fun m hm => ?_
    have hm_prod : stageProjection (novikovDegree F) ωF degx pos k
        (((m.support.sort (· ≤ ·)).map fun j => τ (ofLex j).1 (ofLex j).2 ^ m j).prod) ≠ 0 := by
      intro h0
      apply hm
      dsimp only [g]
      rw [map_mul, h0, zero_mul]
    have hltK : m.sum (fun _ c => c) < K := by
      by_contra hge
      exact hm_prod (hprod_zero_of_large k m (le_of_not_gt hge))
    have hsupp : m.support ⊆ Sk := by
      intro j hj
      refine Finset.mem_image.mpr ⟨(ofLex j), ?_, rfl⟩
      rw [Set.Finite.mem_toFinset]
      intro hτ0
      apply hm_prod
      rw [hprod_stage]
      refine List.prod_eq_zero (List.mem_map.mpr ⟨j, (Finset.mem_sort _).mpr hj, ?_⟩)
      rw [← hstage_τ, hτ0, zero_pow (Finsupp.mem_support_iff.mp hj)]
    refine ⟨hsupp, fun j _ => ?_⟩
    by_cases hj : j ∈ m.support
    · exact lt_of_le_of_lt (Finset.single_le_sum (f := fun i => m i)
        (fun _ _ => Nat.zero_le _) hj) hltK
    · rw [Finsupp.notMem_support_iff.mp hj]
      omega
  · intro m hm
    have hm_prod : stageProjection (novikovDegree F) ωF degx pos n
        (((m.support.sort (· ≤ ·)).map fun j => τ (ofLex j).1 (ofLex j).2 ^ m j).prod) ≠ 0 := by
      intro h0
      apply hm
      dsimp only [g]
      rw [map_mul, h0, zero_mul]
    have hdeg_lt : m.sum (fun _ c => c) < 3 * (n + 1) := by
      by_contra hge
      exact hm_prod (hprod_zero_of_large n m (le_of_not_gt hge))
    have hmodes : ∀ j ∈ m.support, (ofLex j).1 < B := by
      intro j hj
      by_contra hge
      apply hm
      dsimp only [g]
      rw [coordinateLeftDerivative_apply, map_mul, map_zsmul]
      have hFstage : stageProjection (novikovDegree F) ωF degx pos n
          (Fpot (m + Finsupp.single i₀ 1)) = 0 := by
        rw [stageProjection_qrrNovikovExtension]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hdDn : d ∈ Dn := (hDn d).mpr ((Set.Finite.mem_toFinset _).mp hd)
        have hcoeff0 : (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
            (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
            (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
            (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩)
            (m + Finsupp.single i₀ 1)).val.coeff d = 0 := by
          rw [complexOrdinaryNovikovPotential_coeff]
          refine descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero _ _ _ fun word hword => ?_
          have hperm : word.Perm (m + Finsupp.single i₀ 1).toMultiset.toList :=
            List.mem_permutations.mp (List.mem_toFinset.mp hword)
          have hlen : word.length = m.sum (fun _ c => c) + 1 := by
            rw [hperm.length_eq, Multiset.length_toList, Finsupp.card_toMultiset,
              Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl]
            rfl
          have hj_mem : j ∈ word := by
            rw [hperm.mem_iff, Multiset.mem_toList, Finsupp.mem_toMultiset,
              Finsupp.mem_support_iff, Finsupp.add_apply]
            have := Finsupp.mem_support_iff.mp hj
            omega
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hj_mem
          have hsum_ge : B ≤ ∑ r : Fin word.length, (ofLex (word.get r)).1 := by
            have h1 := Finset.single_le_sum (f := fun r : Fin word.length => (ofLex (word.get r)).1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
            rw [hidx] at h1
            omega
          have hcor0 : complexDescendantCorrelator F word.length
              (fun r => (ofLex (word.get r)).1) d (fun r => φ (ofLex (word.get r)).2) = 0 := by
            have hB' := hB (m.sum fun _ c => c) (by omega) d hdDn
            have hcor_eq := hcor_cast hlen d
              (fun r => (ofLex (word.get r)).1)
              (fun r => (ofLex (word.get (Fin.cast hlen.symm r))).1)
              (fun r => φ (ofLex (word.get r)).2)
              (fun r => φ (ofLex (word.get (Fin.cast hlen.symm r))).2)
              (fun _ => rfl) (fun _ => rfl)
            rw [hcor_eq]
            refine hB' _ _ ?_
            have hsum_eq : (∑ r : Fin (m.sum (fun _ c => c) + 1),
                (ofLex (word.get (Fin.cast hlen.symm r))).1) =
                ∑ r : Fin word.length, (ofLex (word.get r)).1 :=
              Fintype.sum_equiv (finCongr hlen.symm) _ _ fun _ => rfl
            rw [hsum_eq]
            exact hsum_ge
          split_ifs
          · rfl
          · rw [hcor0, mul_zero]
        rw [hcoeff0, zero_smul]
      rw [hFstage, smul_zero, mul_zero]
    let μ : (Fin B ×ₗ Fin L) →₀ ℕ :=
      ∑ j ∈ m.support, if h : (ofLex j).1 < B then
        Finsupp.single (toLex (⟨(ofLex j).1, h⟩, (ofLex j).2)) (m j) else 0
    have hmap : Finsupp.mapDomain ι μ = m := by
      have hmap_sum : ∀ (s : Finset (ℕ ×ₗ Fin L)) (f : (ℕ ×ₗ Fin L) → ((Fin B ×ₗ Fin L) →₀ ℕ)),
          Finsupp.mapDomain ι (∑ j ∈ s, f j) = ∑ j ∈ s, Finsupp.mapDomain ι (f j) := by
        intro s f
        induction s using Finset.induction with
        | empty => simp [Finsupp.mapDomain_zero]
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, Finsupp.mapDomain_add, ih]
      dsimp only [μ]
      rw [hmap_sum]
      have hterm : ∀ j ∈ m.support, Finsupp.mapDomain ι
          (if h : (ofLex j).1 < B then
            Finsupp.single (toLex (⟨(ofLex j).1, h⟩, (ofLex j).2)) (m j) else 0) =
          Finsupp.single j (m j) := by
        intro j hj
        split_ifs with hlt
        · rw [Finsupp.mapDomain_single]
          rfl
        · exact absurd (hmodes j hj) hlt
      rw [Finset.sum_congr rfl hterm]
      exact Finsupp.sum_single m
    have hμ_deg : μ.sum (fun _ c => c) = m.sum (fun _ c => c) := by
      rw [← hmap, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    let r := m.sum (fun _ c => c)
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_image.mpr ⟨μ, ?_, hmap⟩
    let lμ : List (Fin B ×ₗ Fin L) := μ.toMultiset.toList
    have hlμ : lμ.length = r := by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      exact hμ_deg
    refine Finset.mem_image.mpr ⟨fun idx : Fin r => lμ.get ⟨idx.val, by rw [hlμ]; exact idx.isLt⟩,
      Finset.mem_univ _, ?_⟩
    apply Finsupp.ext
    intro y
    rw [← Finsupp.count_toMultiset, ← Finsupp.count_toMultiset]
    congr 1
    simp only [map_sum, Finsupp.toMultiset_single, one_smul]
    have hsum_ms : (∑ idx : Fin r, ({lμ.get ⟨idx.val, by rw [hlμ]; exact idx.isLt⟩} : Multiset (Fin B ×ₗ Fin L))) =
        Finset.univ.val.map (fun idx : Fin r => lμ.get ⟨idx.val, by rw [hlμ]; exact idx.isLt⟩) := by
      change (Finset.univ.val.map ((fun x : Fin B ×ₗ Fin L => ({x} : Multiset (Fin B ×ₗ Fin L))) ∘
        fun idx : Fin r => lμ.get ⟨idx.val, by rw [hlμ]; exact idx.isLt⟩)).sum = _
      rw [← Multiset.map_map]
      induction (Finset.univ.val.map (fun idx : Fin r => lμ.get ⟨idx.val, by rw [hlμ]; exact idx.isLt⟩))
        using Multiset.induction_on with
      | empty => simp
      | cons x s ih => simp [ih]
    rw [hsum_ms]
    have hfin : (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) := by
      ext idx
      simp [List.count_eq_one_of_mem (List.nodup_finRange r)]
    rw [hfin]
    have hofFn : List.ofFn (fun idx : Fin r => lμ.get ⟨idx.val, by rw [hlμ]; exact idx.isLt⟩) = lμ := by
      apply List.ext_getElem
      · simp [hlμ]
      · intro idx h1 h2; simp
    change (List.map (fun idx : Fin r => lμ.get ⟨idx.val, by rw [hlμ]; exact idx.isLt⟩)
      (List.finRange r) : Multiset (Fin B ×ₗ Fin L)) = μ.toMultiset
    rw [← List.ofFn_eq_map, hofFn]
    exact Multiset.coe_toList _

/-- Helper 3a: For a single bounded-mode monomial `μ`, the signed stage-`n` projection of the
`germEvaluation` term at `Finsupp.mapDomain ι μ` expands as a sum over `d ∈ Dn` of `Q^d` times the
signed monomial product and the shifted `descendantBulkCoefficient`. -/
private theorem ordinaryJFunction_germEval_monomial_eq
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F))
    (deg : Fin L → ℕ) (cls : ∀ i, cohomologyPart F (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart F) (deg i) (cls i))
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs)
    (n q : ℕ) (a : Fin L) (Dn : Finset (effectiveNumericalCurveClasses F.over.hom))
    (hDn : ∀ d, d ∈ Dn ↔ energyOnEffectiveNumericalClasses F.over.hom 𝒜 d < (n : ℝ) + 1)
    (B : ℕ) (μ : (Fin B ×ₗ Fin L) →₀ ℕ)
    (hcor_perm : ∀ (m : ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
      (ks : Fin m → ℕ) (ws : Fin m → Fin L) (σ : Equiv.Perm (Fin m)),
      complexDescendantCorrelator F m (ks ∘ σ) d (fun i => φ (ws (σ i))) =
        (bulkKoszulSign (fun i => (deg (ws i) : ℤ)) σ : ℂ) *
          complexDescendantCorrelator F m ks d (fun i => φ (ws i))) :
    letI := smoothOfRelativeDimension_dim F
    let ωF := energyOnEffectiveNumericalClasses F.over.hom 𝒜
    let τ := ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t
    let τn : ℕ → Fin L → Stage ωF degx pos n := fun k b =>
      loopCoord ωF degx pos φ n (k : ℤ) b (t.1.1 n)
    let ι : (Fin B ×ₗ Fin L) → (ℕ ×ₗ Fin L) := fun p => toLex (((ofLex p).1 : ℕ), (ofLex p).2)
    let Qd : effectiveNumericalCurveClasses F.over.hom → Stage ωF degx pos n := fun d =>
      Ideal.Quotient.mk (filtration ωF degx pos n)
        (polyMonomial (effectiveNumericalCurveClasses F.over.hom) degx 0 d)
    (-1 : Stage ωF degx pos n) ^ q *
      stageProjection (novikovDegree F) ωF degx pos n
        ((((Finsupp.mapDomain ι μ).support.sort (· ≤ ·)).map fun j =>
            τ (ofLex j).1 (ofLex j).2 ^ (Finsupp.mapDomain ι μ) j).prod *
          coordinateLeftDerivative (fun j => (deg (ofLex j).2 : ℤ)) (toLex (q, a))
            (fun m' => qrrNovikovExtension F 𝒜 h𝒜 pos degx
              (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
                (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
                (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
                (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m')) (Finsupp.mapDomain ι μ)) =
    ∑ d ∈ Dn, Qd d *
      (((μ.support.sort (· ≤ ·)).map fun j =>
        (((-1 : ℤ) ^ ((ofLex j).1 : ℕ)) • τn ((ofLex j).1 : ℕ) (ofLex j).2) ^ μ j).prod *
      algebraMap ℂ (Stage ωF degx pos n)
        (descendantBulkCoefficient (fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ))) μ
          (fun w =>
            complexDescendantCorrelator F (w.length + 1)
              (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
              (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
                (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j))))) := by
  classical
  let := smoothOfRelativeDimension_dim F
  let ωF := energyOnEffectiveNumericalClasses F.over.hom 𝒜
  let τ := ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t
  let τn : ℕ → Fin L → Stage ωF degx pos n := fun k b =>
    loopCoord ωF degx pos φ n (k : ℤ) b (t.1.1 n)
  let i₀ : ℕ ×ₗ Fin L := toLex (q, a)
  let degI : (ℕ ×ₗ Fin L) → ℤ := fun j => (deg (ofLex j).2 : ℤ)
  let oddI : (ℕ ×ₗ Fin L) → Bool := fun j => decide (deg (ofLex j).2 % 2 = 1)
  let ι : (Fin B ×ₗ Fin L) → (ℕ ×ₗ Fin L) := fun p => toLex (((ofLex p).1 : ℕ), (ofLex p).2)
  let Qd : effectiveNumericalCurveClasses F.over.hom → Stage ωF degx pos n := fun d =>
    Ideal.Quotient.mk (filtration ωF degx pos n)
      (polyMonomial (effectiveNumericalCurveClasses F.over.hom) degx 0 d)
  have hι : StrictMono ι := by
    intro x y hxy
    rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨h1, h2⟩
    · exact Prod.Lex.lt_iff.mpr (Or.inl h1)
    · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg Fin.val h1, h2⟩)
  have hcor_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (d : effectiveNumericalCurveClasses F.structureMap)
      (k₁ : Fin n₁ → ℕ) (k₂ : Fin n₂ → ℕ) (u₁ : Fin n₁ → CohomologyRing F)
      (u₂ : Fin n₂ → CohomologyRing F),
      (∀ i, k₁ (Fin.cast h.symm i) = k₂ i) →
      (∀ i, u₁ (Fin.cast h.symm i) = u₂ i) →
      complexDescendantCorrelator F n₁ k₁ d u₁ = complexDescendantCorrelator F n₂ k₂ d u₂ := by
    intro n₁ n₂ h d k₁ k₂ u₁ u₂ hk hu
    subst h
    have hk' : k₁ = k₂ := funext hk
    have hu' : u₁ = u₂ := funext hu
    subst hk'; subst hu'; rfl
  have hstage_τ : ∀ (k : ℕ) (b : Fin L),
      stageProjection (novikovDegree F) ωF degx pos n (τ k b) = τn k b := fun k b => by
    dsimp only [τ, τn]
    rw [ordinaryJFunction_jet_apply]
    exact (stageProjection_qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ t.1 n (k : ℤ) b).trans
      (loopCoord_def ωF degx pos φ n (k : ℤ) b (t.1.1 n)).symm
  change (-1 : Stage ωF degx pos n) ^ q *
      stageProjection (novikovDegree F) ωF degx pos n
        ((((Finsupp.mapDomain ι μ).support.sort (· ≤ ·)).map fun j =>
            τ (ofLex j).1 (ofLex j).2 ^ (Finsupp.mapDomain ι μ) j).prod *
          coordinateLeftDerivative degI i₀
            (fun m' => qrrNovikovExtension F 𝒜 h𝒜 pos degx
              (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
                (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
                (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
                (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m')) (Finsupp.mapDomain ι μ)) =
    ∑ d ∈ Dn, Qd d *
      (((μ.support.sort (· ≤ ·)).map fun j =>
        (((-1 : ℤ) ^ ((ofLex j).1 : ℕ)) • τn ((ofLex j).1 : ℕ) (ofLex j).2) ^ μ j).prod *
      algebraMap ℂ (Stage ωF degx pos n)
        (descendantBulkCoefficient (fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ))) μ
          (fun w =>
            complexDescendantCorrelator F (w.length + 1)
              (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
              (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
                (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j)))))
  rw [coordinateLeftDerivative_apply, map_mul, map_zsmul, map_list_prod, List.map_map,
    stageProjection_qrrNovikovExtension]
  have hDn_eq : ((ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜).2 (n + 1)).toFinset = Dn := by
    ext d
    rw [Set.Finite.mem_toFinset, hDn]
    rfl
  rw [hDn_eq]
  have hsupp_sort : (Finsupp.mapDomain ι μ).support.sort (· ≤ ·) =
      (μ.support.sort (· ≤ ·)).map ι := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
    · exact (Finset.pairwise_sort μ.support (· ≤ ·)).map ι (fun _ _ h => hι.monotone h)
    · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        ((Finset.sort_nodup _ _).map hι.injective)).mpr fun x => ?_
      rw [Finset.mem_sort, List.mem_map]
      have hsupp_eq : (Finsupp.mapDomain ι μ).support = μ.support.image ι :=
        Finsupp.support_mapDomain_of_nonneg (zero_le : 0 ≤ μ) ι
      rw [hsupp_eq, Finset.mem_image]
      simp [Finset.mem_sort]
  have hmon_eq : (((Finsupp.mapDomain ι μ).support.sort (· ≤ ·)).map
        (stageProjection (novikovDegree F) ωF degx pos n ∘
          fun j => τ (ofLex j).1 (ofLex j).2 ^ (Finsupp.mapDomain ι μ) j)).prod =
      ((μ.support.sort (· ≤ ·)).map fun j => τn ((ofLex j).1 : ℕ) (ofLex j).2 ^ μ j).prod := by
    rw [hsupp_sort, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, map_pow, hstage_τ,
      Finsupp.mapDomain_apply_of_injective hι.injective]
    rfl
  rw [hmon_eq, Finset.smul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [complexOrdinaryNovikovPotential_coeff]
  have hodd_iff : ∀ k : ℕ ×ₗ Fin L,
      Odd (degI k) ↔ Odd (if oddI k then (1 : ℤ) else 0) := by
    intro k
    dsimp only [degI, oddI]
    rw [Int.odd_natCast, Nat.odd_iff]
    by_cases h : deg (ofLex k).2 % 2 = 1 <;> simp [h]
  have hfl_eq : fourierLeftBulkCoefficient degI i₀ (Finsupp.mapDomain ι μ) =
      fourierLeftBulkCoefficient (fun k => if oddI k then (1 : ℤ) else 0) i₀
        (Finsupp.mapDomain ι μ) := by
    rw [fourierLeftBulkCoefficient_def, fourierLeftBulkCoefficient_def]
    have hcond : (∃ i, Odd (degI i) ∧ 1 < (Finsupp.mapDomain ι μ) i + Finsupp.single i₀ 1 i) ↔
        (∃ i, Odd (if oddI i then (1 : ℤ) else 0) ∧
          1 < (Finsupp.mapDomain ι μ) i + Finsupp.single i₀ 1 i) :=
      exists_congr fun i => and_congr_left fun _ => hodd_iff i
    have hsum_eq : (Finsupp.mapDomain ι μ).sum (fun i c => if i < i₀ ∧ Odd (degI i) then c else 0) =
        (Finsupp.mapDomain ι μ).sum (fun i c =>
          if i < i₀ ∧ Odd (if oddI i then (1 : ℤ) else 0) then c else 0) :=
      Finsupp.sum_congr fun i _ => if_congr (and_congr_right fun _ => hodd_iff i) rfl rfl
    rw [if_congr hcond rfl (by rw [if_congr (hodd_iff i₀) hsum_eq rfl])]
  let Cd : List (ℕ ×ₗ Fin L) → ℂ := fun word =>
    if d = 0 ∧ word.length < 3 then 0 else
      (-1 : ℂ) ^ (word.map (fun j => (ofLex j).1)).sum *
        complexDescendantCorrelator F word.length (fun i => (ofLex (word.get i)).1) d
          (fun i => φ (ofLex (word.get i)).2)
  have hCd_perm : ∀ (m : ℕ) (w : Fin m → ℕ ×ₗ Fin L) (σ : Equiv.Perm (Fin m)),
      Cd (List.ofFn (w ∘ σ)) = (bulkKoszulSign (degI ∘ w) σ : ℂ) * Cd (List.ofFn w) := by
    intro m w σ
    dsimp only [Cd]
    simp only [List.length_ofFn]
    split_ifs with huns
    · rw [mul_zero]
    · have hpow_sum : ((List.ofFn (w ∘ σ)).map (fun j => (ofLex j).1)).sum =
          ((List.ofFn w).map (fun j => (ofLex j).1)).sum := by
        rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
        exact Equiv.sum_comp σ (fun i => (ofLex (w i)).1)
      rw [hpow_sum]
      have hcor_eq1 := hcor_cast (List.length_ofFn (f := w ∘ σ)) d
        (fun i => (ofLex ((List.ofFn (w ∘ σ)).get i)).1) (fun i => (ofLex (w (σ i))).1)
        (fun i => φ (ofLex ((List.ofFn (w ∘ σ)).get i)).2) (fun i => φ (ofLex (w (σ i))).2)
        (fun i => by simp) (fun i => by simp)
      have hcor_eq2 := hcor_cast (List.length_ofFn (f := w)) d
        (fun i => (ofLex ((List.ofFn w).get i)).1) (fun i => (ofLex (w i)).1)
        (fun i => φ (ofLex ((List.ofFn w).get i)).2) (fun i => φ (ofLex (w i)).2)
        (fun i => by simp) (fun i => by simp)
      rw [hcor_eq1, hcor_eq2]
      change (-1 : ℂ) ^ _ * complexDescendantCorrelator F m ((fun i => (ofLex (w i)).1) ∘ σ) d
          (fun i => φ (ofLex (w (σ i))).2) = _
      rw [hcor_perm m d (fun i => (ofLex (w i)).1) (fun i => (ofLex (w i)).2) σ]
      dsimp only [degI, Function.comp_def]
      ring
  have hCd_sym : ∀ (l₁ : List (ℕ ×ₗ Fin L)) (x y : ℕ ×ₗ Fin L) (l₂ : List (ℕ ×ₗ Fin L)),
      Cd (l₁ ++ x :: y :: l₂) =
        ((-1 : ℚ) ^ (if oddI x = true ∧ oddI y = true then 1 else 0)) •
          Cd (l₁ ++ y :: x :: l₂) := by
    intro l₁ x y l₂
    have h := adjacent_swap_of_perm_koszul degI Cd hCd_perm l₁ x y l₂
    have hodd_eq : ∀ z : ℕ ×ₗ Fin L, decide (Odd (degI z)) = oddI z := fun z => by
      dsimp only [degI, oddI]
      rw [Bool.eq_iff_iff]
      simp [Int.odd_natCast, Nat.odd_iff]
    simpa only [hodd_eq] using h
  have hsnoc := fourierLeft_descendantBulkCoefficient_snoc oddI Cd hCd_sym i₀
    (Finsupp.mapDomain ι μ)
  have hcoeff_eq : (fourierLeftBulkCoefficient degI i₀ (Finsupp.mapDomain ι μ) : ℂ) *
        descendantBulkCoefficient oddI (Finsupp.mapDomain ι μ + Finsupp.single i₀ 1) Cd =
      (-1 : ℂ) ^ q *
        descendantBulkCoefficient (fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ))) μ
          (fun w => (-1 : ℂ) ^ (w.map (fun p => ((ofLex p).1 : ℕ))).sum *
            complexDescendantCorrelator F (w.length + 1)
              (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
              (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
                (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j))) := by
    have h1 : (fourierLeftBulkCoefficient degI i₀ (Finsupp.mapDomain ι μ) : ℂ) *
          descendantBulkCoefficient oddI (Finsupp.mapDomain ι μ + Finsupp.single i₀ 1) Cd =
        descendantBulkCoefficient oddI (Finsupp.mapDomain ι μ) (fun w => Cd (w ++ [i₀])) := by
      rw [hfl_eq]
      have h2 : (((fourierLeftBulkCoefficient (fun k => if oddI k then (1 : ℤ) else 0) i₀
          (Finsupp.mapDomain ι μ) : ℤ) : ℚ) •
            descendantBulkCoefficient oddI (Finsupp.mapDomain ι μ + Finsupp.single i₀ 1) Cd) =
          ((fourierLeftBulkCoefficient (fun k => if oddI k then (1 : ℤ) else 0) i₀
            (Finsupp.mapDomain ι μ) : ℤ) : ℂ) *
            descendantBulkCoefficient oddI (Finsupp.mapDomain ι μ + Finsupp.single i₀ 1) Cd := by
        rw [Rat.smul_def, Rat.cast_intCast]
      rw [← h2, hsnoc]
    rw [h1, descendantBulkCoefficient_mapDomain_strictMono ι hι oddI μ (fun w => Cd (w ++ [i₀]))]
    have hodd_comp : (oddI ∘ ι) = fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ)) := by
      funext p
      dsimp only [Function.comp_apply, oddI, ι]
      rw [Bool.eq_iff_iff]
      simp only [Int.odd_natCast, Nat.odd_iff, ofLex_toLex, decide_eq_true_iff]
      exact decide_eq_true_iff
    rw [hodd_comp]
    let mulQ : ℂ →ₗ[ℚ] ℂ :=
      { toFun := fun z => (-1 : ℂ) ^ q * z
        map_add' := fun x y => mul_add _ x y
        map_smul' := fun c x => by simp only [RingHom.id_apply, Rat.smul_def]; ring }
    have hpull := descendantBulkCoefficient_map mulQ
      (fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ))) μ
      (fun w => (-1 : ℂ) ^ (w.map (fun p => ((ofLex p).1 : ℕ))).sum *
        complexDescendantCorrelator F (w.length + 1)
          (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
          (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
            (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j)))
    change _ = mulQ _
    rw [hpull]
    refine congrArg (descendantBulkCoefficient _ μ) (funext fun w => ?_)
    dsimp only [Cd, mulQ, LinearMap.coe_mk, AddHom.coe_mk]
    have hlen : (w.map ι ++ [i₀]).length = w.length + 1 := by simp
    have hpow_w : ((w.map ι ++ [i₀]).map (fun j => (ofLex j).1)).sum =
        (w.map (fun p => ((ofLex p).1 : ℕ))).sum + q := by
      simp [ι, i₀, List.map_map, Function.comp_def]
    have hcor_snoc : complexDescendantCorrelator F (w.map ι ++ [i₀]).length
        (fun i => (ofLex ((w.map ι ++ [i₀]).get i)).1) d
        (fun i => φ (ofLex ((w.map ι ++ [i₀]).get i)).2) =
      complexDescendantCorrelator F (w.length + 1)
        (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
        (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
          (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j)) := by
      have hget : ∀ j : Fin (w.length + 1),
          (w.map ι ++ [i₀]).get (Fin.cast hlen.symm j) =
            (Fin.snoc (α := fun _ => ℕ ×ₗ Fin L) (fun k => ι (w.get k)) i₀) j := by
        intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc, List.getElem_append_left]
      refine hcor_cast hlen d _ _ _ _ (fun j => ?_) (fun j => ?_)
      · rw [hget j]
        refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc, ι, i₀]
      · rw [hget j]
        refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc, ι, i₀]
    split_ifs with huns
    · have hcor0 : complexDescendantCorrelator F (w.length + 1)
          (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
          (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
            (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j)) = 0 := by
        rw [huns.1, complexDescendantCorrelator_two_unstable F (w.length + 1) (by omega)]
        rfl
      rw [hcor0, mul_zero, mul_zero]
    · rw [hpow_w, hcor_snoc, pow_add]
      ring
  have hpow_const : ∀ w ∈ μ.toMultiset.toList.permutations.toFinset,
      (w.map (fun p : Fin B ×ₗ Fin L => ((ofLex p).1 : ℕ))).sum =
        μ.sum (fun p c => c * ((ofLex p).1 : ℕ)) := by
    intro w hw
    have hperm := List.mem_permutations.mp (List.mem_toFinset.mp hw)
    rw [(hperm.map _).sum_eq]
    have hms : (μ.toMultiset.toList.map (fun p : Fin B ×ₗ Fin L => ((ofLex p).1 : ℕ))).sum =
        (μ.toMultiset.map (fun p : Fin B ×ₗ Fin L => ((ofLex p).1 : ℕ))).sum := by
      conv_rhs => rw [← Multiset.coe_toList (s := μ.toMultiset)]
      rfl
    rw [hms, Finsupp.toMultiset_apply, Finsupp.sum]
    have hms_sum : ∀ (s : Finset (Fin B ×ₗ Fin L)),
        ((∑ j ∈ s, μ j • ({j} : Multiset (Fin B ×ₗ Fin L))).map
          (fun p : Fin B ×ₗ Fin L => ((ofLex p).1 : ℕ))).sum =
          ∑ j ∈ s, μ j * ((ofLex j).1 : ℕ) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, Multiset.map_add, Multiset.sum_add, ih,
          Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
          smul_eq_mul]
    exact hms_sum μ.support
  have hpull_pow : descendantBulkCoefficient
        (fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ))) μ
        (fun w => (-1 : ℂ) ^ (w.map (fun p => ((ofLex p).1 : ℕ))).sum *
          complexDescendantCorrelator F (w.length + 1)
            (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
            (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
              (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j))) =
      (-1 : ℂ) ^ (μ.sum fun p c => c * ((ofLex p).1 : ℕ)) *
        descendantBulkCoefficient
          (fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ))) μ
          (fun w =>
            complexDescendantCorrelator F (w.length + 1)
              (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
              (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
                (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j))) := by
    let mulP : ℂ →ₗ[ℚ] ℂ :=
      { toFun := fun z => (-1 : ℂ) ^ (μ.sum fun p c => c * ((ofLex p).1 : ℕ)) * z
        map_add' := fun x y => mul_add _ x y
        map_smul' := fun c x => by simp only [RingHom.id_apply, Rat.smul_def]; ring }
    change _ = mulP _
    rw [descendantBulkCoefficient_map mulP]
    have hdiff0 : descendantBulkCoefficient
        (fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ))) μ
        (fun w => ((-1 : ℂ) ^ (w.map (fun p => ((ofLex p).1 : ℕ))).sum *
            complexDescendantCorrelator F (w.length + 1)
              (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
              (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
                (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j))) -
          mulP (complexDescendantCorrelator F (w.length + 1)
            (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
            (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
              (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j)))) = 0 := by
      refine descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero _ _ _ fun w hw => ?_
      dsimp only [mulP, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hpow_const w hw, sub_self]
    have hsub_add := descendantBulkCoefficient_add
      (fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ))) μ
      (fun w => ((-1 : ℂ) ^ (w.map (fun p => ((ofLex p).1 : ℕ))).sum *
          complexDescendantCorrelator F (w.length + 1)
            (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
            (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
              (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j))) -
        mulP (complexDescendantCorrelator F (w.length + 1)
          (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
          (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
            (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j))))
      (fun w => mulP (complexDescendantCorrelator F (w.length + 1)
        (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
        (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
          (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j))))
    simp only [sub_add_cancel] at hsub_add
    rw [hsub_add, hdiff0, zero_add]
  have hmon_sign : ((μ.support.sort (· ≤ ·)).map fun j =>
        (((-1 : ℤ) ^ ((ofLex j).1 : ℕ)) • τn ((ofLex j).1 : ℕ) (ofLex j).2) ^ μ j).prod =
      ((-1 : ℤ) ^ (μ.sum fun p c => c * ((ofLex p).1 : ℕ))) •
        ((μ.support.sort (· ≤ ·)).map fun j => τn ((ofLex j).1 : ℕ) (ofLex j).2 ^ μ j).prod := by
    have hlist : ∀ (l : List (Fin B ×ₗ Fin L)),
        (l.map fun j => (((-1 : ℤ) ^ ((ofLex j).1 : ℕ)) • τn ((ofLex j).1 : ℕ) (ofLex j).2) ^ μ j).prod =
        ((-1 : ℤ) ^ (l.map fun j => μ j * ((ofLex j).1 : ℕ)).sum) •
          (l.map fun j => τn ((ofLex j).1 : ℕ) (ofLex j).2 ^ μ j).prod := by
      intro l
      induction l with
      | nil => simp
      | cons j l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [pow_add, ih, smul_pow, smul_mul_smul_comm, ← pow_mul, mul_comm ((ofLex j).1 : ℕ)]
    rw [hlist]
    congr 2
    rw [((Finset.sort_perm_toList μ.support (· ≤ ·)).map _).sum_eq, Finset.sum_map_toList]
    rfl
  have hQcentral : ∀ s : Stage ωF degx pos n, Qd d * s = s * Qd d :=
    monomial_central ωF degx pos n 0 d
  have hsq_q : (-1 : Stage ωF degx pos n) ^ q * (-1 : Stage ωF degx pos n) ^ q = 1 := by
    rw [← pow_add, show q + q = 2 * q by ring, pow_mul]
    norm_num
  have hcomm1 : ∀ (k : ℕ) (s : Stage ωF degx pos n), (-1 : Stage ωF degx pos n) ^ k * s =
      s * (-1 : Stage ωF degx pos n) ^ k := fun k s => by
    simpa only [map_pow, map_neg, map_one] using Algebra.commutes ((-1 : ℂ) ^ k) s
  let Mprod : Stage ωF degx pos n :=
    ((μ.support.sort (· ≤ ·)).map fun j => τn ((ofLex j).1 : ℕ) (ofLex j).2 ^ μ j).prod
  let P : ℕ := μ.sum fun p c => c * ((ofLex p).1 : ℕ)
  let Dval : Stage ωF degx pos n := algebraMap ℂ (Stage ωF degx pos n)
    (descendantBulkCoefficient (fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ))) μ
      (fun w =>
        complexDescendantCorrelator F (w.length + 1)
          (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
          (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
            (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j))))
  change (-1 : Stage ωF degx pos n) ^ q *
      (Mprod * (fourierLeftBulkCoefficient degI i₀ (Finsupp.mapDomain ι μ) •
        (descendantBulkCoefficient oddI (Finsupp.mapDomain ι μ + Finsupp.single i₀ 1) Cd •
          Qd d))) =
    Qd d * (((μ.support.sort (· ≤ ·)).map fun j =>
      (((-1 : ℤ) ^ ((ofLex j).1 : ℕ)) • τn ((ofLex j).1 : ℕ) (ofLex j).2) ^ μ j).prod * Dval)
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, hcoeff_eq, hpull_pow, hmon_sign]
  rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, map_neg, map_one]
  rw [← Int.cast_smul_eq_zsmul ℂ, Algebra.smul_def, Int.cast_pow, Int.cast_neg, Int.cast_one,
    map_pow, map_neg, map_one]
  calc (-1 : Stage ωF degx pos n) ^ q * (Mprod * ((-1) ^ q * ((-1) ^ P * Dval) * Qd d))
      = ((-1 : Stage ωF degx pos n) ^ q * (Mprod * ((-1) ^ q * ((-1) ^ P * Dval)))) * Qd d := by
          simp only [mul_assoc]
    _ = Qd d * ((-1 : Stage ωF degx pos n) ^ q * (Mprod * ((-1) ^ q * ((-1) ^ P * Dval)))) :=
          (hQcentral _).symm
    _ = Qd d * (((-1) ^ P * Mprod) * Dval) := by
          congr 1
          rw [← mul_assoc Mprod ((-1) ^ q), ← hcomm1 q Mprod,
            mul_assoc ((-1) ^ q) Mprod, ← mul_assoc Mprod ((-1) ^ P), ← hcomm1 P Mprod,
            ← mul_assoc ((-1) ^ q) ((-1) ^ q), hsq_q, one_mul]

/-- Helper 3: On each fixed monomial degree `r`, the signed stage-`n` sum of `germEvaluation` terms
over bounded-mode monomials of degree `r` equals the degree-`r` term of the untwisted `wordSeries`. -/
private theorem ordinaryJFunction_germEval_layer_eq
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F))
    (deg : Fin L → ℕ) (cls : ∀ i, cohomologyPart F (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart F) (deg i) (cls i))
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs)
    (n q : ℕ) (a : Fin L) (Dn : Finset (effectiveNumericalCurveClasses F.over.hom))
    (hDn : ∀ d, d ∈ Dn ↔ energyOnEffectiveNumericalClasses F.over.hom 𝒜 d < (n : ℝ) + 1)
    (B r : ℕ) :
    letI := smoothOfRelativeDimension_dim F
    let ωF := energyOnEffectiveNumericalClasses F.over.hom 𝒜
    let τ := ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t
    let ι : (Fin B ×ₗ Fin L) → (ℕ ×ₗ Fin L) := fun p => toLex (((ofLex p).1 : ℕ), (ofLex p).2)
    let degM : Finset ((Fin B ×ₗ Fin L) →₀ ℕ) :=
      (Finset.univ : Finset (Fin r → Fin B ×ₗ Fin L)).image
        (fun w => ∑ i : Fin r, Finsupp.single (w i) 1)
    (-1 : Stage ωF degx pos n) ^ q *
      ∑ μ ∈ degM, stageProjection (novikovDegree F) ωF degx pos n
        ((((Finsupp.mapDomain ι μ).support.sort (· ≤ ·)).map fun j =>
            τ (ofLex j).1 (ofLex j).2 ^ (Finsupp.mapDomain ι μ) j).prod *
          coordinateLeftDerivative (fun j => (deg (ofLex j).2 : ℤ)) (toLex (q, a))
            (fun m' => qrrNovikovExtension F 𝒜 h𝒜 pos degx
              (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
                (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
                (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
                (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m')) (Finsupp.mapDomain ι μ)) =
    ((r.factorial : ℂ)⁻¹) •
      wordSum (fun l : Fin B × Fin L => (deg l.2 : ℤ)) r
        (fun w => ∑ d ∈ Dn,
          Ideal.Quotient.mk (filtration ωF degx pos n)
            (polyMonomial (effectiveNumericalCurveClasses F.over.hom) degx 0 d) *
          algebraMap ℂ (Stage ωF degx pos n)
            (complexDescendantCorrelator F (r + 1)
              (Fin.snoc (α := fun _ => ℕ) (fun j => ((w j).1 : ℕ)) q) d
              (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
                (fun j => (w j).2) a : Fin (r + 1) → Fin L) j))))
        (fun l => ((-1 : ℤ) ^ (l.1 : ℕ)) •
          loopCoord ωF degx pos φ n ((l.1 : ℕ) : ℤ) l.2 (t.1.1 n)) := by
  classical
  let := smoothOfRelativeDimension_dim F
  let ωF := energyOnEffectiveNumericalClasses F.over.hom 𝒜
  let τ := ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t
  let τn : ℕ → Fin L → Stage ωF degx pos n := fun k b =>
    loopCoord ωF degx pos φ n (k : ℤ) b (t.1.1 n)
  let i₀ : ℕ ×ₗ Fin L := toLex (q, a)
  let degI : (ℕ ×ₗ Fin L) → ℤ := fun j => (deg (ofLex j).2 : ℤ)
  let ι : (Fin B ×ₗ Fin L) → (ℕ ×ₗ Fin L) := fun p => toLex (((ofLex p).1 : ℕ), (ofLex p).2)
  let Qd : effectiveNumericalCurveClasses F.over.hom → Stage ωF degx pos n := fun d =>
    Ideal.Quotient.mk (filtration ωF degx pos n)
      (polyMonomial (effectiveNumericalCurveClasses F.over.hom) degx 0 d)
  let degM : Finset ((Fin B ×ₗ Fin L) →₀ ℕ) :=
    (Finset.univ : Finset (Fin r → Fin B ×ₗ Fin L)).image
      (fun w => ∑ i : Fin r, Finsupp.single (w i) 1)
  have ht_adm := (mem_admissibleInputs_iff F 𝒜 h𝒜 pos hpos degx t.1).mp t.2
  have hcor_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (d : effectiveNumericalCurveClasses F.structureMap)
      (k₁ : Fin n₁ → ℕ) (k₂ : Fin n₂ → ℕ) (u₁ : Fin n₁ → CohomologyRing F)
      (u₂ : Fin n₂ → CohomologyRing F),
      (∀ i, k₁ (Fin.cast h.symm i) = k₂ i) →
      (∀ i, u₁ (Fin.cast h.symm i) = u₂ i) →
      complexDescendantCorrelator F n₁ k₁ d u₁ = complexDescendantCorrelator F n₂ k₂ d u₂ := by
    intro n₁ n₂ h d k₁ k₂ u₁ u₂ hk hu
    subst h
    have hk' : k₁ = k₂ := funext hk
    have hu' : u₁ = u₂ := funext hu
    subst hk'; subst hu'; rfl
  obtain ⟨Cflow, hC01, _, _, hCperm, _, _, _⟩ := qrrCorrelatorFlow F (Finset.notMem_empty 0)
    (fun α => absurd α.2 (Finset.notMem_empty α.1)) φ deg hφ
  have hcor_perm : ∀ (m : ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
      (ks : Fin m → ℕ) (ws : Fin m → Fin L) (σ : Equiv.Perm (Fin m)),
      complexDescendantCorrelator F m (ks ∘ σ) d (fun i => φ (ws (σ i))) =
        (bulkKoszulSign (fun i => (deg (ws i) : ℤ)) σ : ℂ) *
          complexDescendantCorrelator F m ks d (fun i => φ (ws i)) := by
    intro m d ks ws σ
    have h1 := congrArg (Polynomial.evalRingHom (0 : Polynomial ℂ)) (hCperm m d ks ws σ)
    rw [map_zsmul] at h1
    simp only [Polynomial.coe_evalRingHom, (hC01 m d (ks ∘ σ) (fun i => φ (ws (σ i)))).1,
      (hC01 m d ks (fun i => φ (ws i))).1] at h1
    change (qrrTwistedCorrelator F ∅ (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1)) m (ks ∘ σ)).2 d
        (fun i => φ (ws (σ i))) =
      bulkKoszulSign (fun i => (deg (ws i) : ℤ)) σ •
        (qrrTwistedCorrelator F ∅ (Finset.notMem_empty 0)
          (fun α => absurd α.2 (Finset.notMem_empty α.1)) m ks).2 d (fun i => φ (ws i)) at h1
    rw [qrrTwistedCorrelator_empty_eq_C_complexDescendantCorrelator,
      qrrTwistedCorrelator_empty_eq_C_complexDescendantCorrelator,
      ← Int.cast_smul_eq_zsmul ℂ, Polynomial.smul_eq_C_mul] at h1
    have h2 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h1
    simpa only [Polynomial.coeff_C_mul, Polynomial.coeff_C_zero] using h2
  have hLHS_split : (-1 : Stage ωF degx pos n) ^ q *
        ∑ μ ∈ degM, stageProjection (novikovDegree F) ωF degx pos n
          ((((Finsupp.mapDomain ι μ).support.sort (· ≤ ·)).map fun j =>
              τ (ofLex j).1 (ofLex j).2 ^ (Finsupp.mapDomain ι μ) j).prod *
            coordinateLeftDerivative degI i₀
              (fun m' => qrrNovikovExtension F 𝒜 h𝒜 pos degx
                (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
                  (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
                  (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
                  (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m')) (Finsupp.mapDomain ι μ)) =
      ∑ d ∈ Dn, Qd d *
        ∑ μ ∈ degM,
          ((μ.support.sort (· ≤ ·)).map fun j =>
            (((-1 : ℤ) ^ ((ofLex j).1 : ℕ)) • τn ((ofLex j).1 : ℕ) (ofLex j).2) ^ μ j).prod *
          algebraMap ℂ (Stage ωF degx pos n)
            (descendantBulkCoefficient (fun p : Fin B ×ₗ Fin L => decide (Odd (deg (ofLex p).2 : ℤ))) μ
              (fun w =>
                complexDescendantCorrelator F (w.length + 1)
                  (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
                  (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
                    (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j)))) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun μ _ =>
      ordinaryJFunction_germEval_monomial_eq F 𝒜 h𝒜 pos hpos degx φ deg cls hcls hφ t n q a
        Dn hDn B μ hcor_perm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  -- Step B: Rewrite RHS as `∑ d ∈ Dn, Qd d * ((r!)⁻¹ • wordSum ...)` and match via `wordSum_eq_sum_finsupp_descendantBulkCoefficient`.
  have hRHS_split : ((r.factorial : ℂ)⁻¹) •
      wordSum (fun l : Fin B × Fin L => (deg l.2 : ℤ)) r
        (fun w => ∑ d ∈ Dn, Qd d *
          algebraMap ℂ (Stage ωF degx pos n)
            (complexDescendantCorrelator F (r + 1)
              (Fin.snoc (α := fun _ => ℕ) (fun j => ((w j).1 : ℕ)) q) d
              (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
                (fun j => (w j).2) a : Fin (r + 1) → Fin L) j))))
        (fun l => ((-1 : ℤ) ^ (l.1 : ℕ)) • τn (l.1 : ℕ) l.2) =
      ∑ d ∈ Dn, Qd d *
        (((r.factorial : ℂ)⁻¹) •
          wordSum (fun l : Fin B ×ₗ Fin L => (deg (ofLex l).2 : ℤ)) r
            (fun w => algebraMap ℂ (Stage ωF degx pos n)
              (complexDescendantCorrelator F (r + 1)
                (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w j)).1 : ℕ)) q) d
                (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
                  (fun j => (ofLex (w j)).2) a : Fin (r + 1) → Fin L) j))))
            (fun l => ((-1 : ℤ) ^ ((ofLex l).1 : ℕ)) • τn ((ofLex l).1 : ℕ) (ofLex l).2)) := by
    rw [wordSum_def, Finset.smul_sum]
    simp only [Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [wordSum_def, Finset.smul_sum, Finset.mul_sum]
    let eLex : (Fin r → Fin B × Fin L) ≃ (Fin r → Fin B ×ₗ Fin L) :=
      Equiv.arrowCongr (Equiv.refl (Fin r)) toLex
    refine Fintype.sum_equiv eLex _ _ fun w => ?_
    have hQc := monomial_central ωF degx pos n 0 d
    rw [← mul_assoc, ← hQc, mul_assoc, mul_smul_comm]
    rfl
  refine hLHS_split.trans (Eq.trans ?_ hRHS_split.symm)
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  let Cd_lex : List (Fin B ×ₗ Fin L) → ℂ := fun w =>
    complexDescendantCorrelator F (w.length + 1)
      (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w.get j)).1 : ℕ)) q) d
      (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
        (fun j => (ofLex (w.get j)).2) a : Fin (w.length + 1) → Fin L) j))
  have hCd_lex_perm : ∀ (m : ℕ) (w : Fin m → Fin B ×ₗ Fin L) (σ : Equiv.Perm (Fin m)),
      Cd_lex (List.ofFn (w ∘ σ)) =
        (bulkKoszulSign ((fun l : Fin B ×ₗ Fin L => (deg (ofLex l).2 : ℤ)) ∘ w) σ : ℂ) *
          Cd_lex (List.ofFn w) := by
    intro m w σ
    dsimp only [Cd_lex]
    have hof1 : ∀ (u : Fin m → Fin B ×ₗ Fin L),
        complexDescendantCorrelator F ((List.ofFn u).length + 1)
          (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex ((List.ofFn u).get j)).1 : ℕ)) q) d
          (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
            (fun j => (ofLex ((List.ofFn u).get j)).2) a : Fin ((List.ofFn u).length + 1) → Fin L) j)) =
        complexDescendantCorrelator F (m + 1)
          (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (u j)).1 : ℕ)) q) d
          (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
            (fun j => (ofLex (u j)).2) a : Fin (m + 1) → Fin L) j)) := by
      intro u
      have hlen : (List.ofFn u).length + 1 = m + 1 := congrArg (· + 1) List.length_ofFn
      refine hcor_cast hlen d _ _ _ _ (fun j => ?_) (fun j => ?_)
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
    rw [hof1 (w ∘ σ), hof1 w]
    let σ' : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.lastCases (Fin.last m) (fun i => Fin.castSucc (σ i))
        invFun := Fin.lastCases (Fin.last m) (fun i => Fin.castSucc (σ.symm i))
        left_inv := fun j => Fin.lastCases (by simp) (fun i => by simp) j
        right_inv := fun j => Fin.lastCases (by simp) (fun i => by simp) j }
    have hσ'_cast : ∀ i : Fin m, σ' (Fin.castSucc i) = Fin.castSucc (σ i) := fun i => by simp [σ']
    have hσ'_last : σ' (Fin.last m) = Fin.last m := by simp [σ']
    have hks : (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w (σ j))).1 : ℕ)) q) =
        (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w j)).1 : ℕ)) q) ∘ σ' := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [hσ'_last, Fin.snoc_last]
      · simp [hσ'_cast, Fin.snoc_castSucc]
    have hws : (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
          (fun j => (ofLex (w (σ j))).2) a : Fin (m + 1) → Fin L) j)) =
        (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
          (fun j => (ofLex (w j)).2) a : Fin (m + 1) → Fin L) (σ' j))) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [hσ'_last, Fin.snoc_last]
      · simp [hσ'_cast, Fin.snoc_castSucc]
    change complexDescendantCorrelator F (m + 1)
        (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w (σ j))).1 : ℕ)) q) d
        (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
          (fun j => (ofLex (w (σ j))).2) a : Fin (m + 1) → Fin L) j)) = _
    rw [hks, hws, hcor_perm (m + 1) d _ _ σ']
    congr 2
    rw [bulkKoszulSign_snoc σ σ' hσ'_cast hσ'_last]
    congr 1
    funext i
    simp [Fin.snoc_castSucc]
  have hτ_par : ∀ l : Fin B ×ₗ Fin L,
      (((-1 : ℤ) ^ ((ofLex l).1 : ℕ)) • τn ((ofLex l).1 : ℕ) (ofLex l).2) ∈
        stageParity (novikovDegree F) ωF degx pos n ((deg (ofLex l).2 : ℤ) : ZMod 2) := fun l =>
    zsmul_mem (loopCoord_mem_stageParity F (novikovDegree F) ωF degx pos φ deg hφ t.1.1 ht_adm.2.1 n
      ((ofLex l).1 : ℤ) (ofLex l).2) _
  have hws_eq := wordSum_eq_sum_finsupp_descendantBulkCoefficient
    (stage_isSuperParity F 𝒜 pos degx n)
    (fun l : Fin B ×ₗ Fin L => (deg (ofLex l).2 : ℤ))
    (fun l => ((-1 : ℤ) ^ ((ofLex l).1 : ℕ)) • τn ((ofLex l).1 : ℕ) (ofLex l).2)
    hτ_par Cd_lex hCd_lex_perm r
  have hws_lhs : wordSum (fun l : Fin B ×ₗ Fin L => (deg (ofLex l).2 : ℤ)) r
        (fun w => algebraMap ℂ (Stage ωF degx pos n) (Cd_lex (List.ofFn w)))
        (fun l => ((-1 : ℤ) ^ ((ofLex l).1 : ℕ)) • τn ((ofLex l).1 : ℕ) (ofLex l).2) =
      wordSum (fun l : Fin B ×ₗ Fin L => (deg (ofLex l).2 : ℤ)) r
        (fun w => algebraMap ℂ (Stage ωF degx pos n)
          (complexDescendantCorrelator F (r + 1)
            (Fin.snoc (α := fun _ => ℕ) (fun j => ((ofLex (w j)).1 : ℕ)) q) d
            (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
              (fun j => (ofLex (w j)).2) a : Fin (r + 1) → Fin L) j))))
        (fun l => ((-1 : ℤ) ^ ((ofLex l).1 : ℕ)) • τn ((ofLex l).1 : ℕ) (ofLex l).2) := by
    rw [wordSum_def, wordSum_def]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 2
    dsimp only [Cd_lex]
    have hlen : (List.ofFn w).length + 1 = r + 1 := congrArg (· + 1) List.length_ofFn
    refine hcor_cast hlen d _ _ _ _ (fun j => ?_) (fun j => ?_)
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
  rw [← hws_lhs, hws_eq]

/-- At every stage `n`, the signed `stageProjection` of the `germEvaluation` of the
`t_q^a`-left-derivative of the ordinary descendant potential at `ordinaryJFunction_jet t` equals
the `a`-th summand of the untwisted `wordSeries` on `Stage n`. -/
theorem ordinaryJFunction_germEval_stageProjection
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F))
    (deg : Fin L → ℕ) (cls : ∀ i, cohomologyPart F (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart F) (deg i) (cls i))
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs)
    (n q : ℕ) (a : Fin L) (Dn : Finset (effectiveNumericalCurveClasses F.over.hom))
    (hDn : ∀ d, d ∈ Dn ↔ energyOnEffectiveNumericalClasses F.over.hom 𝒜 d < (n : ℝ) + 1)
    (B : ℕ)
    (hB : ∀ m, m ≤ 3 * (n + 1) → ∀ d ∈ Dn, ∀ u ks, B ≤ ∑ i, ks i →
      complexDescendantCorrelator F (m + 1) ks d u = 0) :
    letI := smoothOfRelativeDimension_dim F
    letI := qrrRingSupercommutative F 𝒜 pos degx
    letI := qrrRingUniformSpace F 𝒜 pos degx
    letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
    letI := qrrRingIsTopologicalRing F 𝒜 pos degx
    (-1 : Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) ^ q *
      stageProjection (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
        (germEvaluation (coordinateLeftDerivative (fun j => (deg (ofLex j).2 : ℤ))
          (toLex (q, a)) (fun m => qrrNovikovExtension F 𝒜 h𝒜 pos degx
            (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
              (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
              (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
              (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m)))
          (ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t)) =
    wordSeries (fun l : Fin B × Fin L => (deg l.2 : ℤ)) (3 * (n + 1))
      (fun m w => ∑ d ∈ Dn,
        Ideal.Quotient.mk (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)
          (polyMonomial (effectiveNumericalCurveClasses F.over.hom) degx 0 d) *
        algebraMap ℂ (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)
          (complexDescendantCorrelator F (m + 1)
            (Fin.snoc (α := fun _ => ℕ) (fun j => ((w j).1 : ℕ)) q) d
            (fun j => φ ((Fin.snoc (α := fun _ => Fin L) (fun j => (w j).2) a : Fin (m + 1) → Fin L) j))))
      (fun l => ((-1 : ℤ) ^ (l.1 : ℕ)) •
        loopCoord (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos φ n
          ((l.1 : ℕ) : ℤ) l.2 (t.1.1 n)) := by
  classical
  let := smoothOfRelativeDimension_dim F
  let := qrrRingSupercommutative F 𝒜 pos degx
  let := qrrRingUniformSpace F 𝒜 pos degx
  let := qrrRingIsUniformAddGroup F 𝒜 pos degx
  let := qrrRingIsTopologicalRing F 𝒜 pos degx
  let ωF := energyOnEffectiveNumericalClasses F.over.hom 𝒜
  let τ := ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t
  let ι : (Fin B ×ₗ Fin L) → (ℕ ×ₗ Fin L) := fun p => toLex (((ofLex p).1 : ℕ), (ofLex p).2)
  let degM : ℕ → Finset ((Fin B ×ₗ Fin L) →₀ ℕ) := fun r =>
    (Finset.univ : Finset (Fin r → Fin B ×ₗ Fin L)).image
      (fun w => ∑ i : Fin r, Finsupp.single (w i) 1)
  let MB : Finset ((ℕ ×ₗ Fin L) →₀ ℕ) :=
    (Finset.range (3 * (n + 1) + 1)).biUnion fun r => (degM r).image (Finsupp.mapDomain ι)
  have hι : StrictMono ι := by
    intro x y hxy
    rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨h1, h2⟩
    · exact Prod.Lex.lt_iff.mpr (Or.inl h1)
    · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg Fin.val h1, h2⟩)
  have hmap_inj : Function.Injective (Finsupp.mapDomain ι :
      ((Fin B ×ₗ Fin L) →₀ ℕ) → ((ℕ ×ₗ Fin L) →₀ ℕ)) :=
    Finsupp.mapDomain_injective hι.injective
  have hg_gr := fun m => ordinaryJFunction_germEval_term_grading F 𝒜 h𝒜 pos hpos degx φ deg cls hcls hφ t q a m
  obtain ⟨hg_fin, hMB⟩ := ordinaryJFunction_germEval_term_finite F 𝒜 h𝒜 pos hpos degx φ deg cls hcls hφ t n q a Dn hDn B hB
  rw [germEvaluation_def, stageProjection_tsum_of_homogeneous F 𝒜 pos degx _
    ((deg a : ℤ) + 2 * (q : ℤ) - 2 * (TopologicalSpace.dim F.over.left : ℤ) + 4, (deg a : ZMod 2))
    hg_gr hg_fin n MB hMB]
  have hsum_finset : ∀ {α : Type} (s : Finset α) (f : α → ((Fin B ×ₗ Fin L) →₀ ℕ)),
      (∑ i ∈ s, f i).sum (fun _ c => c) = ∑ i ∈ s, (f i).sum (fun _ c => c) := by
    intro α s f
    induction s using Finset.induction with
    | empty => simp [Finsupp.sum_zero_index]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (3 * (n + 1) + 1)) : Set ℕ)
      (fun r => (degM r).image (Finsupp.mapDomain ι)) := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    obtain ⟨μ₁, hμ₁, rfl⟩ := Finset.mem_image.mp hm₁
    obtain ⟨μ₂, hμ₂, heq⟩ := Finset.mem_image.mp hm₂
    obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hμ₁
    obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp hμ₂
    have hdeg1 : (Finsupp.mapDomain ι (∑ i : Fin r₁, Finsupp.single (w₁ i) 1)).sum (fun _ c => c) = r₁ := by
      rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), hsum_finset]
      simp
    have hdeg2 : (Finsupp.mapDomain ι (∑ i : Fin r₂, Finsupp.single (w₂ i) 1)).sum (fun _ c => c) = r₂ := by
      rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), hsum_finset]
      simp
    rw [heq] at hdeg2
    exact hne (hdeg1.symm.trans hdeg2)
  rw [Finset.sum_biUnion hdisj, Finset.mul_sum, wordSeries_def]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => hmap_inj h)]
  exact ordinaryJFunction_germEval_layer_eq F 𝒜 h𝒜 pos hpos degx φ deg cls hcls hφ t n q a Dn hDn B r

end HodgeAtoms.QRR
