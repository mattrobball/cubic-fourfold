module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.kahler_real_lefschetz_wedge_pow_mem_harmonic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.kahler_smooth_wedge_pow_injective
import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Graded
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

universe u v

open TauCeti Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
variable {X : Type v} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ω X]

/-- On a compact Hausdorff complex manifold of complex dimension `n`, left wedging with the
`k`-th power of a Kähler form induces an `ℝ`-linear equivalence between the complementary
canonical real harmonic spaces of degrees `n - k` and `n + k`, acting by `α ↦ σ∧k ∧ α`. -/
@[blueprint "kahler_harmonic_wedge_pow_bijective"]
theorem kahlerHarmonicWedgePow_bijective (n : ℕ) (hn : Module.finrank ℂ E = n)
    [CompactSpace X] [T2Space X]
    (σ : SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (k : ℕ) (hk : k ≤ n) :
    letI : IsManifold 𝓘(ℝ, E) ∞ X := IsManifold.of_le (n := ω) le_top
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    let q := n - k
    let r := 2 * k + q
    let o := complexManifoldOrientation E X
    let hq : q + r = 2 * Module.finrank ℂ E := by omega
    let hr : r + q = 2 * Module.finrank ℂ E := by omega
    ∃ (e : ↥(harmonicForms o hq) ≃ₗ[ℝ] ↥(harmonicForms o hr)),
      ∀ α : ↥(harmonicForms o hq),
        (e α).1 = SmoothForm.wedge (σ.wedgePow k) α.1 := by
  let : IsManifold 𝓘(ℝ, E) ∞ X := IsManifold.of_le (n := ω) le_top
  let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.compatible.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let q := n - k
  let r := 2 * k + q
  let o := complexManifoldOrientation E X
  have hq : q + r = 2 * Module.finrank ℂ E := by omega
  have hr : r + q = 2 * Module.finrank ℂ E := by omega
  have hq_sub : q + (2 * Module.finrank ℂ E - q) = 2 * Module.finrank ℂ E := by omega
  have hr_sub : r + (2 * Module.finrank ℂ E - r) = 2 * Module.finrank ℂ E := by omega
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : BoundarylessManifold 𝓘(ℝ, E) X := inferInstance
  -- Harmonic membership does not depend on the chosen complementary degree.
  have hHarmMem : ∀ {d l₁ l₂ : ℕ} (h₁ : d + l₁ = 2 * Module.finrank ℂ E)
      (h₂ : d + l₂ = 2 * Module.finrank ℂ E) {φ : SmoothForm 𝓘(ℝ, E) X ℝ d},
      φ ∈ harmonicForms o h₁ → φ ∈ harmonicForms o h₂ := by
    intro d l₁ l₂ h₁ h₂ φ hφ
    have hl : l₁ = l₂ := by omega
    subst hl
    exact hφ
  have hj : 2 * k + q ≤ 2 * Module.finrank ℂ E := by omega
  have hBk_mem :
      ∀ (α : SmoothForm 𝓘(ℝ, E) X ℝ q),
        α ∈ harmonicForms o hq →
          SmoothForm.wedge (σ.wedgePow k) α ∈ harmonicForms o hr := by
    intro α hα
    have hα' : α ∈ harmonicForms o hq_sub := hHarmMem hq hq_sub hα
    have hmem := kahlerRealLefschetz_wedgePow_mem_harmonic σ hσ q k hj α hα'
    exact hHarmMem hr_sub hr hmem
  let fSmooth :
      SmoothForm 𝓘(ℝ, E) X ℝ q →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) X ℝ r :=
    SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) (σ.wedgePow k)
  have hfSmooth_eq (α : SmoothForm 𝓘(ℝ, E) X ℝ q) :
      fSmooth α = SmoothForm.wedge (σ.wedgePow k) α := by
    rw [SmoothForm.wedge_def]
  have hfSmooth_mem :
      ∀ α : ↥(harmonicForms o hq),
        fSmooth α ∈ harmonicForms o hr := by
    intro α
    rw [hfSmooth_eq]
    exact hBk_mem α.1 α.2
  let L : ↥(harmonicForms o hq) →ₗ[ℝ] ↥(harmonicForms o hr) :=
    LinearMap.codRestrict (harmonicForms o hr)
      (fSmooth.comp (Submodule.subtype (harmonicForms o hq))) hfSmooth_mem
  have hfSmooth_inj :
      Function.Injective
        (fSmooth.comp (Submodule.subtype (harmonicForms o hq))) :=
    (kahlerSmoothWedgePow_injective n hn σ hσ k hk).comp
      (Submodule.injective_subtype _)
  have hL_inj : Function.Injective L := by
    intro α β hαβ
    exact hfSmooth_inj (congrArg Subtype.val hαβ)
  -- Abstract finrank surjectivity: install FD as ordinary arguments so sealed
  -- harmonicForms instances are never duplicated.
  have surj_of_inj_of_finrank_eq
      {V W : Type (max u v)} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
      (hV : FiniteDimensional ℝ V) (hW : FiniteDimensional ℝ W)
      (eStar : V ≃ₗ[ℝ] W) (f : V →ₗ[ℝ] W) (hinj : Function.Injective f) :
      Function.Surjective f := by
    have := hV
    have := hW
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (LinearEquiv.finrank_eq eStar)).1 hinj
  let eStar := harmonicForms.hodgeStar (k := q) (l := r) o hq hr
  have hL_surj : Function.Surjective L :=
    surj_of_inj_of_finrank_eq
      (finiteDimensional_harmonicForms o hq)
      (finiteDimensional_harmonicForms o hr) eStar L hL_inj
  let eHarm : ↥(harmonicForms o hq) ≃ₗ[ℝ] ↥(harmonicForms o hr) :=
    LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  refine ⟨eHarm, fun α => ?_⟩
  have hval : ↑(eHarm α) = fSmooth ↑α := rfl
  rw [hval, hfSmooth_eq]

end HodgeAtoms
