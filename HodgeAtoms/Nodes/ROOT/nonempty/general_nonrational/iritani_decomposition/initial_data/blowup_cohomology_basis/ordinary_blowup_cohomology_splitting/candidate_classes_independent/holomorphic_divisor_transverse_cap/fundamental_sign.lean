module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_integral_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.fundamental_sign_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.fundamental_sign_zero

public section

open CategoryTheory AlgebraicTopology.Singular Manifold MonoidalCategory TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- **Fundamental classes of orientations which differ by a sign.** If the local orientations of
two homological orientations of a compact manifold differ by the integer factor `ε` at every
point, so do their complex fundamental classes. -/
theorem fundamentalClassOver_eq_zsmul {M E E' : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E M]
    [ChartedSpace E' M] {n : ℕ} (o : HomologicalOrientation M E n)
    (o' : HomologicalOrientation M E' n) (hn : Module.finrank ℝ E = n)
    (hn' : Module.finrank ℝ E' = n) (ε : ℤ)
    (h : ∀ x, (relativeHomologyULiftIntegralIso (pointComplementPair x) n).hom (o x).val =
      ε • (relativeHomologyULiftIntegralIso (pointComplementPair x) n).hom (o' x).val) :
    o.fundamentalClassOver hn ℂ = (ε : ℂ) • o'.fundamentalClassOver hn' ℂ := by
  have hZ : ε • o'.fundamentalClass hn' = o.fundamentalClass hn := by
    refine o.eq_fundamentalClass hn fun x ↦ ?_
    apply (ModuleCat.mono_iff_injective
      (relativeHomologyULiftIntegralIso (pointComplementPair x) n).hom).1 inferInstance
    refine Eq.trans ?_ (h x).symm
    rw [map_zsmul]
    refine (map_zsmul _ _ _).trans ?_
    congr 2
    exact o'.singularHomologyToLocalHomology_fundamentalClass hn' x
  rw [HomologicalOrientation.fundamentalClassOver_def,
    HomologicalOrientation.fundamentalClassOver_def, ← hZ]
  exact (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℂ ε _).symm

/-- The local classes of the orientation `complexChartTauOrientation` of a compact complex
manifold are the local classes of its holomorphic charts. -/
theorem complexChartTauOrientation_localClass (c : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Fin c → ℂ) M] [IsManifold 𝓘(ℂ, Fin c → ℂ) ω M] (x : M) :
    letI := (complexChartTauOrientation c M).choose
    (relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * c)).hom
        ((complexChartTauOrientation c M).choose_spec.choose x).val =
      chartLocalClass c (chartAt (Fin c → ℂ) x) x (mem_chart_source _ x) := by
  let _ := (complexChartTauOrientation c M).choose
  set oP := (complexChartTauOrientation c M).choose_spec.choose
  have hproj := ConcreteCategory.congr_hom
    (proper_degree_integral_projection (pointComplementPair x) (2 * c))
    (oP.fundamentalClass (Module.finrank_fin_fun ℝ))
  have h1 := (singularHomologyToLocalHomology_eq_singularHomologyπ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) x (oP.fundamentalClass (Module.finrank_fin_fun ℝ))).symm.trans
    (oP.singularHomologyToLocalHomology_fundamentalClass (Module.finrank_fin_fun ℝ) x)
  refine (congrArg (relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * c)).hom
    h1.symm).trans (hproj.symm.trans ?_)
  exact (complexChartTauOrientation c M).choose_spec.choose_spec x _
    (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)

/-- **The sign of the complex fundamental class.** For a compact complex manifold of dimension
`k + 1`, the complex fundamental class normalized by holomorphic charts is `(-1)^(k + 1)` times
the fundamental class of the orientation of its complex structure. -/
theorem coefficientFundamentalClass_complexChart_succ (k : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (Fin (k + 1) → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) ω M] [IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) 1 M]
    [IsManifold 𝓘(ℝ, Fin (k + 1) → ℂ) 1 M]
    (hr : 2 * Module.finrank ℂ (Fin (k + 1) → ℂ) = 2 * k + 1 + 1)
    (hd : Module.finrank ℝ (Fin (k + 1) → ℂ) = 2 * k + 1 + 1) :
    letI := (complexChartTauOrientation (k + 1) M).choose
    coefficientFundamentalClass ℂ (2 * (k + 1)) M
        (complexChartTauOrientation (k + 1) M).choose_spec.choose =
      (-1 : ℂ) ^ (k + 1) • (((TauCeti.complexManifoldOrientation (Fin (k + 1) → ℂ) M).reindex
          (finCongr hr)).toHomologicalOrientation hd).fundamentalClassOver hd ℂ := by
  let _ := (complexChartTauOrientation (k + 1) M).choose
  have h := fundamentalClassOver_eq_zsmul (n := 2 * k + 1 + 1)
    (complexChartTauOrientation (k + 1) M).choose_spec.choose
    (((TauCeti.complexManifoldOrientation (Fin (k + 1) → ℂ) M).reindex
      (finCongr hr)).toHomologicalOrientation hd) (Module.finrank_fin_fun ℝ) hd ((-1) ^ (k + 1))
    (fun x ↦ by
      refine (complexChartTauOrientation_localClass (k + 1) M x).trans ?_
      rw [localClass_complexManifoldOrientation k M hr hd x, smul_smul, ← pow_add,
        Even.neg_one_pow ⟨k + 1, rfl⟩, one_smul])
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  exact h

/-- In dimension zero the complex fundamental class normalized by holomorphic charts is the
fundamental class of the orientation of the complex structure. -/
theorem coefficientFundamentalClass_complexChart_zero (M : Type) [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (Fin 0 → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω M] [IsManifold 𝓘(ℂ, Fin 0 → ℂ) 1 M]
    [IsManifold 𝓘(ℝ, Fin 0 → ℂ) 1 M]
    (hr : 2 * Module.finrank ℂ (Fin 0 → ℂ) = 0) (hd : Module.finrank ℝ (Fin 0 → ℂ) = 0) :
    letI := (complexChartTauOrientation 0 M).choose
    coefficientFundamentalClass ℂ (2 * 0) M (complexChartTauOrientation 0 M).choose_spec.choose =
      (((TauCeti.complexManifoldOrientation (Fin 0 → ℂ) M).reindex
          (finCongr hr)).toHomologicalOrientationOfZeroDim).fundamentalClassOver hd ℂ := by
  let _ := (complexChartTauOrientation 0 M).choose
  have h := fundamentalClassOver_eq_zsmul (n := 0)
    (complexChartTauOrientation 0 M).choose_spec.choose
    (((TauCeti.complexManifoldOrientation (Fin 0 → ℂ) M).reindex
      (finCongr hr)).toHomologicalOrientationOfZeroDim) (Module.finrank_fin_fun ℝ) hd 1
    (fun x ↦ by
      refine (complexChartTauOrientation_localClass 0 M x).trans ?_
      rw [localClass_complexManifoldOrientation_zero M hr x, one_smul])
  rw [Int.cast_one, one_smul] at h
  exact h

end HodgeAtoms
