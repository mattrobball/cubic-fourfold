module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A continuous logarithm of a holomorphic line-bundle transition is smooth (as a real
C^∞ map). The core is required to be holomorphically smooth, i.e. `IsContMDiff` at order `ω`
with respect to the complex model; continuity alone does not suffice. -/
@[blueprint "connection_log_smooth"]
theorem connectionLogSmooth {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    (hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω) (i j : ι)
    (S : Set Y) (hS : IsOpen S)
    (hSsub : S ⊆ Z.baseSet i ∩ Z.baseSet j) (f : Y → ℂ)
    (hf : ContinuousOn f S)
    (hexp : ∀ y ∈ S, Complex.exp (f y) = Z.coordChange i j y (1 : ℂ)) :
    ∀ y ∈ S, ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ f y := by
  intro y hy
  have hyb : y ∈ Z.baseSet i ∩ Z.baseSet j := hSsub hy
  haveI : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω := hZ
  -- The scalar transition function is holomorphically smooth.
  have hgC : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω
      (fun x => Z.coordChange i j x 1) (Z.baseSet i ∩ Z.baseSet j) :=
    (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).contMDiff.comp_contMDiffOn
      (Z.contMDiffOn_coordChange 𝓘(ℂ, Fin n → ℂ) i j)
  -- Restrict scalars to `ℝ` and lower the order from `ω` to `∞`.
  have hgRω : ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ω
      (fun x => Z.coordChange i j x 1) (Z.baseSet i ∩ Z.baseSet j) := by
    have h := hgC.restrictScalars ℝ
    rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
  have hgR : ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun x => Z.coordChange i j x 1) (Z.baseSet i ∩ Z.baseSet j) :=
    hgRω.of_le le_top
  have hgAt : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun x => Z.coordChange i j x 1) y :=
    (hgR.mono hSsub).contMDiffAt (hS.mem_nhds hy)
  have hgy_ne : Z.coordChange i j y 1 ≠ 0 := by
    rw [← hexp y hy]
    exact Complex.exp_ne_zero _
  -- `Complex.log` is real-smooth at `1`, as an ordinary map `ℂ → ℂ`.
  have hlogℝ : ContDiffAt ℝ ∞ Complex.log 1 :=
    (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
  have hdivC : ContDiffAt ℝ ∞ (fun z : ℂ => z / Z.coordChange i j y 1)
      (Z.coordChange i j y 1) :=
    contDiffAt_id.div_const _
  have hlogdivC : ContDiffAt ℝ ∞
      (fun z : ℂ => Complex.log (z / Z.coordChange i j y 1))
      (Z.coordChange i j y 1) := by
    have hlog' : ContDiffAt ℝ ∞ Complex.log
        (Z.coordChange i j y 1 / Z.coordChange i j y 1) := by
      rw [div_self hgy_ne]
      exact hlogℝ
    exact ContDiffAt.comp (f := fun z : ℂ => z / Z.coordChange i j y 1)
      (Z.coordChange i j y 1) hlog' hdivC
  have houtC : ContDiffAt ℝ ∞
      (fun z : ℂ => f y + Complex.log (z / Z.coordChange i j y 1))
      (Z.coordChange i j y 1) :=
    contDiffAt_const.add hlogdivC
  have hF : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun x => f y + Complex.log (Z.coordChange i j x 1 / Z.coordChange i j y 1)) y :=
    ContDiffAt.comp_contMDiffAt (f := fun x => Z.coordChange i j x 1) (x := y)
      houtC hgAt
  -- Near `y`, the imaginary part of `f x - f y` lies in `(-π, π)`.
  have hfAt : ContinuousAt f y := hf.continuousAt (hS.mem_nhds hy)
  have hcontIm : ContinuousAt (fun x => (f x - f y).im) y :=
    (hfAt.sub_const (f y)).im
  have htend : Filter.Tendsto (fun x => (f x - f y).im) (nhds y) (nhds 0) := by
    have h0 : (0 : ℝ) = (f y - f y).im := by simp
    rw [h0]
    exact hcontIm
  have hevI : ∀ᶠ x in nhds y, (f x - f y).im ∈ Set.Ioo (-Real.pi) Real.pi := by
    have hmem : Set.Ioo (-Real.pi) Real.pi ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
    exact htend hmem
  have hevEq : f =ᶠ[nhds y]
      (fun x => f y + Complex.log (Z.coordChange i j x 1 / Z.coordChange i j y 1)) := by
    filter_upwards [hS.mem_nhds hy, hevI] with x hxS hxI
    show f x = f y + Complex.log (Z.coordChange i j x 1 / Z.coordChange i j y 1)
    have h1 : Z.coordChange i j x 1 / Z.coordChange i j y 1
        = Complex.exp (f x - f y) := by
      rw [Complex.exp_sub, hexp x hxS, hexp y hy]
    have h2 : Complex.log (Complex.exp (f x - f y)) = f x - f y :=
      Complex.log_exp hxI.1 hxI.2.le
    rw [h1, h2]
    abel
  exact hF.congr_of_eventuallyEq hevEq

end HodgeAtoms
