module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.j_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.admissible_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_ring.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_stage_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.geometric_untwisting
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph.api
import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum

namespace HodgeAtoms.QRR

/-- The coefficient family of the admissible input loop `t`: the displacement that makes the
J-function of `t` a point of the ordinary genus-zero Givental cone. -/
noncomputable def ordinaryJFunction_jet
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (deg : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    ℕ → Fin L → variableRing F 𝒜 pos degx :=
  fun k b => qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ t.1 (k : ℤ) b

/-- Each coefficient of the input loop has the degree and parity of its tangent direction. -/
theorem ordinaryJFunction_jet_grading
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (deg : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    letI := qrrRingSupercommutative F 𝒜 pos degx
    letI := qrrRingUniformSpace F 𝒜 pos degx
    letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
    letI := qrrRingIsTopologicalRing F 𝒜 pos degx
    ∀ (k : ℕ) (b : Fin L), ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t k b ∈
      SupercommutativeRing.grading (A := variableRing F 𝒜 pos degx)
        (2 - (deg b : ℤ) - 2 * (k : ℤ), -(deg b : ZMod 2)) := by
  intro k b
  letI := qrrRingSupercommutative F 𝒜 pos degx
  letI := qrrRingUniformSpace F 𝒜 pos degx
  letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
  letI := qrrRingIsTopologicalRing F 𝒜 pos degx
  have ht : t.1.1 ∈ loopDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
      degx pos (cohomologyPart F) 2 :=
    (mem_admissibleInputs_iff F 𝒜 h𝒜 pos hpos degx t.1).mp t.2 |>.2.1
  have hsupp := (qrrLoopCoeff_finiteSupport_homogeneous F 𝒜 pos degx φ deg hφ 2 t.1.1 ht (k : ℤ) b).1
  rw [mem_qrrRing_grading_iff F 𝒜 h𝒜 pos hpos degx,
    mem_ringDegree_iff F 𝒜 h𝒜 pos hpos degx]
  refine ⟨Or.inl ?_, ?_⟩
  · push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2]
    ring
  · show qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ t.1 (k : ℤ) b ∈
      LinearMap.range (degreewiseCompletionOf (polyQuotientData (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos)
          (2 - (deg b : ℤ) - 2 * (k : ℤ)))
    rw [show qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ t.1 (k : ℤ) b =
        (open scoped Classical in
         ∑ u ∈ (qrrLoopCoeff_finiteSupport F 𝒜 pos degx φ deg hφ t.1 (k : ℤ) b).toFinset,
          degreewiseCompletionOf (polyQuotientData (novikovDegree F)
            (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) u
            ⟨fun n => qrrStageDegreeProj F 𝒜 pos degx n u
                ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
                    degx pos n)).repr
                  (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n
                    (k : ℤ) (t.1.1 n)) b),
              qrrLoopCoeff_compatible F 𝒜 pos degx φ deg hφ t.1 (k : ℤ) b u⟩) from
      qrrLoopCoeffFamily_def (F := F) (𝒜 := 𝒜) (pos := pos) (degx := degx)
        (φ := φ) (degree := deg) (hφ := hφ) (h := t.1) (k := (k : ℤ)) (i := b)]
    apply Submodule.sum_mem
    intro u hu
    rw [Set.Finite.mem_toFinset] at hu
    have huw := Set.mem_singleton_iff.mp (hsupp hu)
    subst huw
    exact ⟨_, rfl⟩

/-- Each coefficient of the input loop is topologically nilpotent. -/
theorem ordinaryJFunction_jet_nilpotent
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (deg : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    letI := qrrRingSupercommutative F 𝒜 pos degx
    letI := qrrRingUniformSpace F 𝒜 pos degx
    letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
    letI := qrrRingIsTopologicalRing F 𝒜 pos degx
    ∀ (k : ℕ) (b : Fin L),
      IsTopologicallyNilpotent (ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t k b) := by
  intro k b
  letI := qrrRingSupercommutative F 𝒜 pos degx
  letI := qrrRingUniformSpace F 𝒜 pos degx
  letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
  letI := qrrRingIsTopologicalRing F 𝒜 pos degx
  classical
  rw [IsTopologicallyNilpotent, Filter.tendsto_def]
  intro U hU
  obtain ⟨N, hNU⟩ := (qrrRing_topologyConditions F 𝒜 pos degx).2 U hU
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · refine Filter.eventually_atTop.mpr ⟨0, fun m _ => ?_⟩
    have htop : qrrRingFiltration F 𝒜 pos degx 0 = ⊤ := qrrRingFiltration_zero F 𝒜 pos degx
    apply hNU
    rw [htop]
    trivial
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    refine Filter.eventually_atTop.mpr ⟨3 * (n + 1), fun m hm => hNU ?_⟩
    have hmem : t.1 ∈ loopPositive (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
        degx pos (cohomologyPart F) ∧
        t.1.1 ∈ loopDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
          degx pos (cohomologyPart F) 2 ∧ t.1.1 0 = 0 :=
      (mem_admissibleInputs_iff F 𝒜 h𝒜 pos hpos degx t.1).mp t.2
    have hsmall := (input_coordinates F (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
      degx pos φ t.1 hmem n).1 k b
    have hstage : stageProjection (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
        degx pos n (ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t k b) =
        loopCoord (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos φ n (k : ℤ) b (t.1.1 n) :=
      (stageProjection_qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ t.1 n (k : ℤ) b).trans
        (loopCoord_def (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos φ n (k : ℤ) b (t.1.1 n)).symm
    have hmemfil : ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t k b ^ m ∈
        qrrRingFiltration F 𝒜 pos degx (n + 1) := by
      rw [mem_qrrRingFiltration_succ F 𝒜 pos degx]
      rw [map_pow, hstage]
      rw [← List.prod_replicate]
      refine stageSmall_prod (ω := energyOnEffectiveNumericalClasses F.over.hom 𝒜) (degx := degx)
        (pos := pos) (fun d e => map_add _ d e) (ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜).1
        n (List.replicate m (loopCoord (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos φ n (k : ℤ) b (t.1.1 n)))
        ?_ ?_
      · simp only [List.length_replicate]
        exact hm
      · intro x hx
        rw [List.mem_replicate] at hx
        obtain ⟨_, rfl⟩ := hx
        exact hsmall
    exact hmemfil


/-- At a fixed stage, the loop coordinate of a degree-two homogeneous element is supported at
only finitely many modes. -/
theorem loopCoord_finite_modes
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (deg : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (n : ℕ) (y : LoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (CohomologyRing F) n)
    (hy : y ∈ loopStageDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
      degx pos (cohomologyPart F) n 2)
    (b : Fin L) :
    {k : ℤ | loopCoord (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos φ n k b y ≠ 0}.Finite := by
  classical
  let ωF := energyOnEffectiveNumericalClasses F.over.hom 𝒜
  let Dn := ((ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜).2 ((n : ℝ) + 1)).toFinset
  have hDn : ∀ d, d ∈ Dn ↔ ωF d < (n + 1 : ℝ) := by
    intro d
    change d ∈ Dn ↔ energyOnEffectiveNumericalClasses F.over.hom 𝒜 d < (n + 1 : ℝ)
    simp only [Dn, Set.Finite.mem_toFinset]
    rfl
  have hVfin : Set.Finite {j : J | pos j < n + 1} := by
    have h := (Set.finite_lt_nat (n + 1)).preimage
      (f := pos) (fun a _ b _ h => hpos.injective h)
    simpa [Set.preimage_setOf_eq] using h
  have hW := stage_finite_nonzero_pieces (degΓ := novikovDegree F) (ω := ωF)
    (degx := degx) (pos := pos) n Dn hDn hVfin
  have hinj : Function.Injective (fun k : ℤ => 2 - (deg b : ℤ) - 2 * k) := by
    intro k l h
    linarith
  refine (hW.preimage fun k _ l _ h => hinj h).subset ?_
  intro k hk
  show (fun k : ℤ => 2 - (deg b : ℤ) - 2 * k) k ∈
    {u : ℤ | TauCeti.GradedAlgebra.quotientPiece (polyGrading (novikovDegree F) degx).piece
      (filtration ωF degx pos n) u ≠ ⊥}
  intro hbot
  apply hk
  have hmem := loopCoord_mem_quotientPiece (F := F) (degΓ := novikovDegree F)
    (ω := ωF) (degx := degx) (pos := pos) (φ := φ) (deg := deg) (hφ := hφ) n 2 y hy k b
  rw [hbot] at hmem
  simpa [ωF] using hmem

/-- Only finitely many coefficients of the input loop lie outside any neighbourhood of zero. -/
theorem ordinaryJFunction_jet_finite
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (deg : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    letI := qrrRingSupercommutative F 𝒜 pos degx
    letI := qrrRingUniformSpace F 𝒜 pos degx
    letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
    letI := qrrRingIsTopologicalRing F 𝒜 pos degx
    ∀ U ∈ nhds (0 : variableRing F 𝒜 pos degx),
      {j : ℕ × Fin L | ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t j.1 j.2 ∉ U}.Finite := by
  intro U hU
  letI := qrrRingSupercommutative F 𝒜 pos degx
  letI := qrrRingUniformSpace F 𝒜 pos degx
  letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
  letI := qrrRingIsTopologicalRing F 𝒜 pos degx
  classical
  obtain ⟨N, hNU⟩ := (qrrRing_topologyConditions F 𝒜 pos degx).2 U hU
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · refine Set.finite_empty.subset ?_
    intro j hj
    apply hj
    apply hNU
    rw [qrrRingFiltration_zero F 𝒜 pos degx]
    trivial
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    let ωF := energyOnEffectiveNumericalClasses F.over.hom 𝒜
    have hmem := (mem_admissibleInputs_iff F 𝒜 h𝒜 pos hpos degx t.1).mp t.2
    have hy : t.1.1 n ∈ loopStageDegree (novikovDegree F) ωF degx pos (cohomologyPart F) n 2 :=
      ((mem_loopDegree_iff (novikovDegree F) ωF degx pos (cohomologyPart F) 2 t.1.1).mp
        hmem.2.1).2 n
    have hKnat : ∀ b : Fin L,
        {k : ℕ | loopCoord ωF degx pos φ n (k : ℤ) b (t.1.1 n) ≠ 0}.Finite := by
      intro b
      have hK := loopCoord_finite_modes F 𝒜 h𝒜 pos hpos degx φ deg hφ n (t.1.1 n) hy b
      exact hK.preimage (fun k _ l _ h => by exact_mod_cast h)
    let Sj : Finset (ℕ × Fin L) := Finset.univ.biUnion fun b =>
      (hKnat b).toFinset.image fun k => (k, b)
    have hSj : (↑Sj : Set (ℕ × Fin L)).Finite := Sj.finite_toSet
    refine hSj.subset ?_
    intro j hj
    by_contra hjS
    have hzero : loopCoord ωF degx pos φ n (j.1 : ℤ) j.2 (t.1.1 n) = 0 := by
      by_contra hne
      apply hjS
      refine Finset.mem_biUnion.mpr ⟨j.2, Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨j.1, ?_, rfl⟩
      rw [Set.Finite.mem_toFinset]
      exact hne
    have hstage : stageProjection (novikovDegree F) ωF degx pos n
        (ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t j.1 j.2) = 0 := by
      refine (stageProjection_qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ t.1 n
        (j.1 : ℤ) j.2).trans ?_
      rw [← loopCoord_def]
      exact hzero
    have hmemF : ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t j.1 j.2 ∈
        qrrRingFiltration F 𝒜 pos degx (n + 1) :=
      (mem_qrrRingFiltration_succ F 𝒜 pos degx).mpr hstage
    exact hj (hNU hmemF)


/-- The coefficients of the input loop are an admissible displacement of the formal graph. -/
theorem ordinaryJFunction_jet_mem_germDisplacements
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (deg : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    letI := qrrRingSupercommutative F 𝒜 pos degx
    letI := qrrRingUniformSpace F 𝒜 pos degx
    letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
    letI := qrrRingIsTopologicalRing F 𝒜 pos degx
    ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t ∈
      germDisplacements (A := variableRing F 𝒜 pos degx) (fun i => (deg i : ℤ)) := by
  letI := qrrRingSupercommutative F 𝒜 pos degx
  letI := qrrRingUniformSpace F 𝒜 pos degx
  letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
  letI := qrrRingIsTopologicalRing F 𝒜 pos degx
  rw [mem_germDisplacements_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro k i
    exact ordinaryJFunction_jet_grading F 𝒜 h𝒜 pos hpos degx φ deg hφ t k i
  · intro k i
    exact ordinaryJFunction_jet_nilpotent F 𝒜 h𝒜 pos hpos degx φ deg hφ t k i
  · intro U hU
    exact ordinaryJFunction_jet_finite F 𝒜 h𝒜 pos hpos degx φ deg hφ t U hU


/-- Elements of `A_F` are determined by all their stage projections. -/
theorem qrr_eq_of_stageProjection_eq
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {a b : variableRing F 𝒜 pos degx}
    (h : ∀ n : ℕ, stageProjection (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n a =
      stageProjection (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n b) : a = b := by
  letI := qrrRingSupercommutative F 𝒜 pos degx
  letI := qrrRingUniformSpace F 𝒜 pos degx
  letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
  letI := qrrRingIsTopologicalRing F 𝒜 pos degx
  have hsep := (qrrRing_completeSeparated F 𝒜 pos degx).2.2.2
  have hzero : a - b = 0 := by
    apply hsep
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [qrrRingFiltration_zero F 𝒜 pos degx]
      trivial
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      rw [mem_qrrRingFiltration_succ F 𝒜 pos degx]
      rw [map_sub, h m, sub_self]
  exact sub_eq_zero.mp hzero

end HodgeAtoms.QRR
