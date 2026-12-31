module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.finite_borel_atlas_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.finite_borel_atlas_complex_stage
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelUnit

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Glue the normalized trivializations for a compact complex manifold with a
jointly holomorphic action of the nonzero complex scalars. -/
@[blueprint "finite_borel_atlas_of_holomorphic_action"]
theorem finiteBorelAtlasOfHolomorphicAction
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : ℕ) [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    (hhol : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
      (fun p : ℂ × Y => borelUnit p.1 • p.2) {p | p.1 ≠ 0}) :
    BorelStageComplexManifolds Y d := by
  classical
  change ∀ s,
    ∃ (_ : T2Space (borelApproximation Y s))
      (_ : CompactSpace (borelApproximation Y s))
      (charts : ChartedSpace (Fin (d + s) → ℂ) (borelApproximation Y s)),
      letI := charts
      IsManifold 𝓘(ℂ, Fin (d + s) → ℂ) ω (borelApproximation Y s) ∧
        ∀ i : Fin (s + 1),
          IsLocalDiffeomorph (N := borelApproximation Y s)
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            𝓘(ℂ, Fin (d + s) → ℂ) ω
            (fun p : (Fin s → ℂ) × Y =>
              let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
              (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
                ⟨v, by
                  intro hv
                  have h := congrFun hv i
                  simp [v] at h⟩ p.2 : borelApproximation Y s))
  intro s
  have hT2 : T2Space (borelApproximation Y s) := finiteBorelAtlasSeparation Y s
  have hCompact : CompactSpace (borelApproximation Y s) := by
    letI : MulAction ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :=
      SubMulAction.mulAction _
    letI : MulAction ℂˣ
        ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y) := Prod.mulAction
    change CompactSpace (Quotient (MulAction.orbitRel ℂˣ
      ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y)))
    let S := Metric.sphere (0 : Fin (s + 1) → ℂ) 1
    let ι : S × Y → (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y := fun p =>
      (⟨p.1.1, by
        intro hp
        have hs : (0 : Fin (s + 1) → ℂ) ∈ S := by
          simpa [hp] using p.1.property
        have h01 : (0 : ℝ) = 1 := by simpa [S, dist_self] using hs
        exact zero_ne_one h01⟩, p.2)
    have hι : Continuous ι := by
      have hfst : Continuous fun p : S × Y =>
          (⟨p.1.1, by
            intro hp
            have hs : (0 : Fin (s + 1) → ℂ) ∈ S := by
              simpa [hp] using p.1.property
            have h01 : (0 : ℝ) = 1 := by simpa [S, dist_self] using hs
            exact zero_ne_one h01⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := by
        refine (Topology.IsInducing.subtypeVal.continuous_iff).2 ?_
        have hval : Continuous fun p : S × Y => (p.1.1 : Fin (s + 1) → ℂ) :=
          continuous_subtype_val.comp continuous_fst
        exact hval
      exact hfst.prodMk continuous_snd
    let K : Set ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y) := ι '' Set.univ
    have hK : IsCompact K := by
      have : CompactSpace S := by infer_instance
      letI : CompactSpace S := this
      change IsCompact (ι '' Set.univ)
      exact isCompact_univ.image hι
    have hKG : ∀ x : (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y,
        ∃ t : ℂˣ, (t • x.1, t • x.2) ∈ K := by
      rintro ⟨v, y⟩
      let r : ℝ := ‖(v : Fin (s + 1) → ℂ)‖
      have hr : 0 < r := by
        dsimp [r]
        exact norm_pos_iff.mpr v.property
      let t : ℂˣ := Units.mk0 ((r⁻¹ : ℝ) : ℂ) (by
        exact_mod_cast (inv_ne_zero (ne_of_gt hr)))
      have htv : (t : ℂ) = ((r⁻¹ : ℝ) : ℂ) := rfl
      have htnorm : ‖(t : ℂ)‖ = r⁻¹ := by
        rw [htv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      have hnorm : ‖((t • v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :
          Fin (s + 1) → ℂ)‖ = 1 := by
        change ‖(t : ℂ) • (v : Fin (s + 1) → ℂ)‖ = 1
        rw [norm_smul, htnorm]
        dsimp [r]
        exact inv_mul_cancel₀ (ne_of_gt hr)
      refine ⟨t, ?_⟩
      change (t • v, t • y) ∈ ι '' Set.univ
      refine ⟨(⟨(t • v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)), ?_⟩,
        t • y), Set.mem_univ _, ?_⟩
      · change dist ((t • v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :
          Fin (s + 1) → ℂ) 0 = 1
        rw [dist_zero_right]
        exact hnorm
      · rfl
    exact TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact hK hKG
  obtain ⟨charts, hStage⟩ := finiteBorelAtlasComplexStage Y d hhol s
  letI := charts
  have hManifold := hStage.1
  have hCharts := hStage.2
  exact ⟨hT2, hCompact, charts, hManifold, hCharts⟩

end HodgeAtoms
