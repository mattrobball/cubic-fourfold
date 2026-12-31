module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Local logarithmic metric weights for a holomorphic line bundle. -/
@[blueprint "chern_metric_potentials"]
theorem exists_chernMetricPotentials {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y] {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    (_hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω) :
    ∃ φ : ι → Y → ℝ, (∀ j, ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (φ j) (Z.baseSet j)) ∧
      (∀ j k y, y ∈ Z.baseSet j ∩ Z.baseSet k →
        φ j y - φ k y = Real.log (‖Z.coordChange j k y (1 : ℂ)‖ ^ 2)) := by
  classical
  let I := 𝓘(ℝ, Fin n → ℂ)
  have hPU : ∃ ρ : SmoothPartitionOfUnity ι I Y, ρ.IsSubordinate Z.baseSet := by
    letI : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (Fin n → ℂ) Y
    letI : SigmaCompactSpace Y := inferInstance
    exact SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ Z.baseSet
      (fun j => Z.isOpen_baseSet j)
      (fun y _ => Set.mem_iUnion.mpr ⟨Z.indexAt y, Z.mem_baseSet_at y⟩)
  obtain ⟨ρ, hρ⟩ := hPU
  have hcoordC (j l : ι) :
      ContMDiffOn (𝓘(ℂ, Fin n → ℂ)) (𝓘(ℂ, ℂ)) ω
        (fun y => Z.coordChange j l y (1 : ℂ)) (Z.baseSet j ∩ Z.baseSet l) := by
    letI : Z.IsContMDiff (𝓘(ℂ, Fin n → ℂ)) ω := _hZ
    have h : ContMDiffOn (𝓘(ℂ, Fin n → ℂ))
        (𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (Z.coordChange j l)
        (Z.baseSet j ∩ Z.baseSet l) :=
      Z.contMDiffOn_coordChange (𝓘(ℂ, Fin n → ℂ)) j l
    exact h.clm_apply contMDiffOn_const
  have hcoordR (j l : ι) :
      ContMDiffOn I (𝓘(ℝ, ℂ)) ∞
        (fun y => Z.coordChange j l y (1 : ℂ)) (Z.baseSet j ∩ Z.baseSet l) := by
    rw [contMDiffOn_iff]
    refine ⟨(hcoordC j l).continuousOn, ?_⟩
    intro x y
    have hc := ((contMDiffOn_iff).1 (hcoordC j l)).2 x y
    simpa [I, extChartAt_coe] using (hc.restrict_scalars ℝ).of_le le_top
  have hcoord_ne {j l : ι} {y : Y}
      (hy : y ∈ Z.baseSet j ∩ Z.baseSet l) :
      Z.coordChange j l y (1 : ℂ) ≠ 0 := by
    intro hz
    have hcomp := Z.coordChange_comp j l j y ⟨⟨hy.1, hy.2⟩, hy.1⟩ (1 : ℂ)
    rw [hz, map_zero, Z.coordChange_self j y hy.1 1] at hcomp
    norm_num at hcomp
  have hRe : ContDiff ℝ ∞ (RCLike.re : ℂ → ℝ) :=
    (RCLike.reCLM : StrongDual ℝ ℂ).contDiff
  have hIm : ContDiff ℝ ∞ (RCLike.im : ℂ → ℝ) :=
    (RCLike.imCLM : StrongDual ℝ ℂ).contDiff
  have hnormSq : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
    simpa [Complex.normSq_apply] using (hRe.mul hRe).add (hIm.mul hIm)
  have hlogAt {j l : ι} {y : Y}
      (hy : y ∈ Z.baseSet j ∩ Z.baseSet l) :
      ContMDiffAt I (𝓘(ℝ, ℝ)) ∞
        (fun y => Real.log (‖Z.coordChange j l y (1 : ℂ)‖ ^ 2)) y := by
    have hnear : Z.baseSet j ∩ Z.baseSet l ∈ nhds y :=
      IsOpen.mem_nhds ((Z.isOpen_baseSet j).inter (Z.isOpen_baseSet l)) hy
    have hsmooth : ContMDiffAt I (𝓘(ℝ, ℂ)) ∞
        (fun y => Z.coordChange j l y (1 : ℂ)) y :=
      (hcoordR j l y hy).contMDiffAt hnear
    have hnorm : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2)
        (Z.coordChange j l y (1 : ℂ)) := by
      simpa [← Complex.normSq_eq_norm_sq] using hnormSq.contDiffAt
    have hlog : ContDiffAt ℝ ∞ Real.log
        (‖Z.coordChange j l y (1 : ℂ)‖ ^ 2) :=
      Real.contDiffAt_log.2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hcoord_ne hy)))
    have hlogFunction : ContDiffAt ℝ ∞
        (fun z : ℂ => Real.log (‖z‖ ^ 2)) (Z.coordChange j l y (1 : ℂ)) :=
      ContDiffAt.comp (f := fun z : ℂ => ‖z‖ ^ 2) (g := Real.log)
        (Z.coordChange j l y (1 : ℂ)) hlog hnorm
    exact (contMDiffAt_iff_contDiffAt.mpr hlogFunction).comp y hsmooth
  let φ : ι → Y → ℝ := fun j y =>
    ∑ᶠ l, ρ l y * Real.log (‖Z.coordChange j l y (1 : ℂ)‖ ^ 2)
  refine ⟨φ, ?_, ?_⟩
  · intro j y hyj
    have hsum : ContMDiffAt I (𝓘(ℝ, ℝ)) ∞
        (fun y => ∑ᶠ l, ρ l y • Real.log (‖Z.coordChange j l y (1 : ℂ)‖ ^ 2)) y := by
      apply ρ.contMDiffAt_finsum
      intro l hyl
      exact hlogAt (j := j) (l := l) ⟨hyj, hρ l hyl⟩
    simpa only [smul_eq_mul, φ] using hsum.contMDiffWithinAt
  · intro j k y hy
    have hlogCocycle {l : ι} (hyl : y ∈ Z.baseSet l) :
        Real.log (‖Z.coordChange j l y (1 : ℂ)‖ ^ 2) =
          Real.log (‖Z.coordChange j k y (1 : ℂ)‖ ^ 2) +
            Real.log (‖Z.coordChange k l y (1 : ℂ)‖ ^ 2) := by
      have hcomp : Z.coordChange j l y (1 : ℂ) =
          Z.coordChange j k y (1 : ℂ) * Z.coordChange k l y (1 : ℂ) := by
        calc
          Z.coordChange j l y (1 : ℂ) =
              Z.coordChange k l y (Z.coordChange j k y (1 : ℂ)) :=
            (Z.coordChange_comp j k l y ⟨hy, hyl⟩ (1 : ℂ)).symm
          _ = Z.coordChange j k y (1 : ℂ) * Z.coordChange k l y (1 : ℂ) := by
            simpa [smul_eq_mul] using
              (map_smul (Z.coordChange k l y) (Z.coordChange j k y (1 : ℂ)) (1 : ℂ))
      have hjk : Z.coordChange j k y (1 : ℂ) ≠ 0 := hcoord_ne hy
      have hkl : Z.coordChange k l y (1 : ℂ) ≠ 0 := hcoord_ne ⟨hy.2, hyl⟩
      rw [hcomp, norm_mul, mul_pow, Real.log_mul
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hjk))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hkl))]
    have hpotential (i : ι) :
        φ i y = ∑ l ∈ ρ.toPartitionOfUnity.finsupport y,
          (ρ.toPartitionOfUnity l) y * Real.log (‖Z.coordChange i l y (1 : ℂ)‖ ^ 2) := by
      simp only [φ]
      symm
      calc
        _ = ∑ᶠ l, (ρ.toPartitionOfUnity l) y *
              Real.log (‖Z.coordChange i l y (1 : ℂ)‖ ^ 2) := by
          simpa only [smul_eq_mul] using
            ρ.toPartitionOfUnity.sum_finsupport_smul_eq_finsum
              (x₀ := y) (fun l y => Real.log (‖Z.coordChange i l y (1 : ℂ)‖ ^ 2))
        _ = ∑ᶠ l, ρ l y * Real.log (‖Z.coordChange i l y (1 : ℂ)‖ ^ 2) :=
          finsum_congr fun l => rfl
    have hsumρ : ∑ l ∈ ρ.toPartitionOfUnity.finsupport y,
        (ρ.toPartitionOfUnity l) y = 1 :=
      ρ.toPartitionOfUnity.sum_finsupport (Set.mem_univ y)
    rw [hpotential j, hpotential k, ← Finset.sum_sub_distrib]
    calc
      (∑ l ∈ ρ.toPartitionOfUnity.finsupport y,
          ((ρ.toPartitionOfUnity l) y * Real.log (‖Z.coordChange j l y (1 : ℂ)‖ ^ 2) -
            (ρ.toPartitionOfUnity l) y * Real.log (‖Z.coordChange k l y (1 : ℂ)‖ ^ 2)))
          = ∑ l ∈ ρ.toPartitionOfUnity.finsupport y,
              (ρ.toPartitionOfUnity l) y * Real.log (‖Z.coordChange j k y (1 : ℂ)‖ ^ 2) := by
            apply Finset.sum_congr rfl
            intro l hl
            have hylSupport : y ∈ tsupport (ρ.toPartitionOfUnity l) := by
              change y ∈ closure (Function.support (ρ.toPartitionOfUnity l))
              apply subset_closure
              apply Function.mem_support.mpr
              simpa only [Function.mem_support] using
                (ρ.toPartitionOfUnity.mem_finsupport y).1 hl
            rw [hlogCocycle (hρ l hylSupport)]
            ring_nf
      _ = (∑ l ∈ ρ.toPartitionOfUnity.finsupport y, (ρ.toPartitionOfUnity l) y) *
            Real.log (‖Z.coordChange j k y (1 : ℂ)‖ ^ 2) := by
          rw [Finset.sum_mul]
      _ = Real.log (‖Z.coordChange j k y (1 : ℂ)‖ ^ 2) := by
        rw [hsumρ, one_mul]

end HodgeAtoms
