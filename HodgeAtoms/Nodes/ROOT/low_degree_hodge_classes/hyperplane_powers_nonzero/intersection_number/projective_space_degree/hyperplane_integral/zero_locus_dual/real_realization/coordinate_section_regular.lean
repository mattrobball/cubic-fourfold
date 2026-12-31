module

meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Parametric
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

public section

open TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)

/-- The section of `O(1)` given by the last homogeneous coordinate is regular. -/
@[blueprint "coordinate_section_regular"]
theorem coordinateHyperplaneSection_regular (m : ℕ) :
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1
    letI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
    haveI : ∀ x, FiniteDimensional ℝ (V.Fiber x) := fun _ =>
      inferInstanceAs (FiniteDimensional ℝ ℂ)
    TauCeti.IsRegularSectionParameter (X := Fin (m + 1) → ℂ) (Λ := Unit)
      (M := (CP (m + 1))) (B := (CP (m + 1))) (F := ℂ) (E := V.Fiber)
      (fun z : (CP (m + 1)) × Unit => z.1)
      (fun z => Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
        (MvPolynomial.X (Fin.last (m + 1))) z.1) () := by
  dsimp only []
  letI : VectorBundle ℝ ℂ (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1).Fiber :=
    VectorBundle.restrictScalars ℝ ℂ ℂ _
  refine TauCeti.isRegularSectionParameter_iff.mpr ?_
  intro x hx
  have hzero : Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
      (MvPolynomial.X (Fin.last (m + 1))) x = 0 := hx
  have hmk : Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
      (MvPolynomial.X (Fin.last (m + 1)))
      (Projectivization.mk ℂ x.rep x.rep_ne_zero) = 0 := by
    rw [Projectivization.mk_rep x]
    exact hzero
  have hrep : x.rep (Fin.last (m + 1)) = 0 := by
    have h := (Projectivization.homogeneousSection_mk_eq_zero_iff (𝕜 := ℂ) (n := m + 1)
      (MvPolynomial.isHomogeneous_X ℂ (Fin.last (m + 1))) x.rep x.rep_ne_zero).mp hmk
    simpa using h
  have hne_rep : x.rep ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).indexAt x) ≠ 0 :=
    Projectivization.rep_indexAt_twistCore_ne_zero (𝕜 := ℂ) (n := m + 1) (1 : ℤ) x
  have hi_ne : (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).indexAt x ≠
      Fin.last (m + 1) := by
    intro h
    apply hne_rep
    rw [h]
    exact hrep
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1),
      ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).indexAt x).succAbove k =
        Fin.last (m + 1) := by
    have hmem : Fin.last (m + 1) ∈ Set.range
        ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).indexAt x).succAbove := by
      rw [Fin.range_succAbove]
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun h => hi_ne h.symm
    exact hmem
  have hcoord : ∀ y ∈ Projectivization.affineOpen
        ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).indexAt x),
      ((trivializationAt ℂ (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).Fiber x)
        ⟨y, Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
          (MvPolynomial.X (Fin.last (m + 1))) y⟩).2 =
        (Projectivization.affineChart
          ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).indexAt x) y) k := by
    intro y hy
    have h1 := Projectivization.homogeneousSection_coord (𝕜 := ℂ) (n := m + 1) (d := 1)
      (P := MvPolynomial.X (Fin.last (m + 1)))
      (MvPolynomial.isHomogeneous_X ℂ (Fin.last (m + 1))) hy
    have h2 := Projectivization.twistCore_trivializationAt_apply_snd (𝕜 := ℂ) (n := m + 1)
      (1 : ℤ) x y (Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
        (MvPolynomial.X (Fin.last (m + 1))) y)
    simp only [Nat.cast_one] at h1
    rw [h2, h1, TauCeti.eval_dehomogenize]
    simp only [MvPolynomial.eval_X]
    rw [← hk, Fin.insertNth_apply_succAbove]
  have hchart_eq : ∀ y : CP (m + 1),
      Projectivization.affineChart
          ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).indexAt x) y =
        extChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) x y := by
    intro y
    rw [TauCeti.extChartAt_model_apply_eq_chartAt_apply,
      Projectivization.chartAt_eq_affineOpenPartialHomeomorph_twistCore_indexAt
        (𝕜 := ℂ) (n := m + 1) (1 : ℤ) x,
      Projectivization.coe_affineOpenPartialHomeomorph]
  have hchart : HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ)
      (extChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) x) x
      (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ)) :=
    TauCeti.hasMFDerivAt_extChartAt_self x
  have hproj : HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ)
      (fun v : Fin (m + 1) → ℂ => v k) (extChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) x x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ) k) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ) k).hasMFDerivAt
  have hc_g : HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ)
      (fun y : CP (m + 1) => (Projectivization.affineChart
          ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).indexAt x) y) k) x
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ) k).comp
        (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ))) := by
    have hcomp := hproj.comp x hchart
    refine hcomp.congr_of_eventuallyEq_abuse ?_
    exact Filter.EventuallyEq.of_eq (funext fun y => by rw [hchart_eq y]; exact rfl)
  have heq : (fun y : CP (m + 1) =>
        ((trivializationAt ℂ (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).Fiber x)
          ⟨y, Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
            (MvPolynomial.X (Fin.last (m + 1))) y⟩).2) =ᶠ[nhds x]
      (fun y : CP (m + 1) => (Projectivization.affineChart
          ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).indexAt x) y) k) := by
    filter_upwards [(Projectivization.isOpen_affineOpen
        ((Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).indexAt x)).mem_nhds
        (Projectivization.mem_affineOpen_twistCore_indexAt (𝕜 := ℂ) (n := m + 1) (1 : ℤ) x)]
      with y hy
    exact hcoord y hy
  have hc : HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ)
      (fun y : CP (m + 1) =>
        ((trivializationAt ℂ (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).Fiber x)
          ⟨y, Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
            (MvPolynomial.X (Fin.last (m + 1))) y⟩).2) x
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ) k).comp
        (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ))) :=
    hc_g.congr_of_eventuallyEq_abuse heq
  show Function.Surjective ⇑(TauCeti.sectionLinearization (F := ℂ)
    (E := (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).Fiber)
    𝓘(ℝ, Fin (m + 1) → ℂ)
    (fun y : CP (m + 1) => y)
    (fun y : CP (m + 1) => Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
      (MvPolynomial.X (Fin.last (m + 1))) y) x)
  refine (TauCeti.surjective_sectionLinearization_iff (𝕜 := ℝ) (F := ℂ)
    (e := trivializationAt ℂ (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).Fiber x)
    continuousAt_id ?_ hc.mdifferentiableAt hzero).mpr ?_
  · simp
  · have hmv : ∀ v : TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x,
        mvfderiv 𝓘(ℝ, Fin (m + 1) → ℂ)
          (fun y : CP (m + 1) =>
            ((trivializationAt ℂ
              (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) (1 : ℤ)).Fiber x)
              ⟨y, Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
                (MvPolynomial.X (Fin.last (m + 1))) y⟩).2) x v = v k := by
      intro v
      rw [mvfderiv_apply_eq_mfderiv_apply, hc.mfderiv]
      exact rfl
    intro z
    refine ⟨Pi.single k z, ?_⟩
    have hsingle := hmv (Pi.single k z)
    simpa using hsingle

end HodgeAtoms
