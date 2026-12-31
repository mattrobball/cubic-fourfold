module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.GDelta.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.eventually_neg_of_ker
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

open Topology Metric

namespace HodgeAtoms

/-- Let `P` be a family of linear maps `V → Y`, of class `C¹` near `a₀`, let `T a` be subspaces of `V`
on which `P a` is zero, let `q` be a bilinear form which is positive on the nonzero vectors of `T a`
orthogonal to a fixed vector `h` of all `T a`. If `q` is negative on the nonzero vectors orthogonal to
`h` that are killed by all derivatives of `P` at `a₀`, then there is one ball around `a₀` in which, for
each `v` that is not a multiple of `h`, the set of the `a` with `v ∈ T a` is nowhere dense. -/
@[blueprint "nl_nowhere_dense"]
theorem exists_ball_isNowhereDense {A V Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : A → V →L[ℝ] Y) (a₀ : A) (hP : ContDiffAt ℝ 1 P a₀)
    (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : V) (hh : q h h ≠ 0) (T : A → Submodule ℝ V)
    (hTh : ∀ᶠ a in 𝓝 a₀, h ∈ T a) (hTP : ∀ᶠ a in 𝓝 a₀, ∀ v ∈ T a, P a v = 0)
    (hTq : ∀ᶠ a in 𝓝 a₀, ∀ v ∈ T a, q v h = 0 → v ≠ 0 → 0 < q v v)
    (h₀ : ∀ v, v ≠ 0 → q v h = 0 → (∀ D, fderiv ℝ P a₀ D v = 0) → q v v < 0) :
    ∃ r > 0, ∀ v, v ∉ Submodule.span ℝ {h} → IsNowhereDense {a | a ∈ ball a₀ r ∧ v ∈ T a} := by
  -- a ball where `P` is of class `C¹` and the three properties of `T` hold
  have hC : ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ 1 P a := hP.eventually (by simp)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hC.and (hTh.and (hTP.and hTq)))
  let U : Set A := ball a₀ r₁
  let V₀ : Submodule ℝ V := LinearMap.ker (q.flip h)
  -- the derivatives of `P` as linear maps on the orthogonal of `h`
  let L : U → V₀ →L[ℝ] (A →L[ℝ] Y) := fun a =>
    (ContinuousLinearMap.flip (fderiv ℝ P a.1)).comp V₀.subtypeL
  have hL : Continuous L := by
    have h1 : Continuous (fun a : U => fderiv ℝ P a.1) := by
      refine continuous_iff_continuousAt.mpr fun a => ?_
      exact (((hball a.1 a.2).1.fderiv_right (m := 0) (by simp)).continuousAt).comp
        continuous_subtypeVal.continuousAt
    exact ((ContinuousLinearMap.flipₗᵢ ℝ A V Y).continuous.comp h1).clm_comp continuous_const
  have hq : Continuous (fun v : V₀ => q v.1 v.1) := by
    have h1 : Continuous (fun v : V => q v v) := by
      let q' : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).toLinearMap ∘ₗ q)
      exact q'.continuous.clm_apply continuous_id
    exact h1.comp continuous_subtypeVal
  have hneg := eventually_neg_of_ker (fun v : V₀ => q v.1 v.1) hq
    (fun c v => by simp; ring) L hL ⟨a₀, mem_ball_self hr₁⟩ (fun v hv hLv =>
      h₀ v.1 (fun h0 => hv (Subtype.ext h0)) (LinearMap.mem_ker.mp v.2)
        fun D => congrArg (fun l : A →L[ℝ] Y => l D) hLv)
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hneg
  obtain ⟨r₂, hr₂, hneg⟩ := Metric.eventually_nhds_iff_ball.mp hneg
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun v hv => ?_⟩
  -- the part of `v` orthogonal to `h`
  let v₀ : V := v - (q v h / q h h) • h
  have hv₀h : q v₀ h = 0 := by
    simp only [v₀, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hh, sub_self]
  have hv₀ : v₀ ≠ 0 := fun h0 => hv (Submodule.mem_span_singleton.mpr ⟨_, (sub_eq_zero.mp h0).symm⟩)
  set Z : Set A := {a | a ∈ ball a₀ (min r₁ r₂) ∧ v ∈ T a} with hZ
  have hZ₁ {a : A} (ha : a ∈ ball a₀ (min r₁ r₂)) : a ∈ ball a₀ r₁ :=
    ball_subset_ball (min_le_left _ _) ha
  have hZT {a : A} (ha : a ∈ Z) : v₀ ∈ T a :=
    (T a).sub_mem ha.2 ((T a).smul_mem _ (hball a (hZ₁ ha.1)).2.1)
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro b hb
  -- a point of the set inside the interior of its closure
  obtain ⟨a, ha, haZ⟩ := mem_closure_iff.mp (interior_subset hb) _ isOpen_interior hb
  have hW : interior (closure Z) ∩ ball a₀ (min r₁ r₂) ∈ 𝓝 a :=
    (isOpen_interior.inter isOpen_ball).mem_nhds ⟨ha, haZ.1⟩
  have hzero : (fun c => P c v₀) =ᶠ[𝓝 a] fun _ => 0 := by
    refine Filter.mem_of_superset hW fun c hc => ?_
    have hcont : ContinuousAt (fun c => P c v₀) c :=
      ((hball c (hZ₁ hc.2)).1.continuousAt).clm_apply continuousAt_const
    have hmem := hcont.continuousWithinAt.mem_closure_image (interior_subset hc.1)
    have himg : (fun c => P c v₀) '' Z ⊆ {0} := by
      rintro _ ⟨c', hc', rfl⟩
      exact (hball c' (hZ₁ hc'.1)).2.2.1 v₀ (hZT hc')
    exact (closure_minimal himg isClosed_singleton) hmem
  have hker (D : A) : fderiv ℝ P a D v₀ = 0 := by
    have hd := (hball a (hZ₁ haZ.1)).1.differentiableAt (by simp)
    have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v₀ a)).unique
      ((hasFDerivAt_const (0 : Y) a).congr_of_eventuallyEq hzero)
    simpa using congrArg (fun l : A →L[ℝ] Y => l D) h1
  have h1 : q v₀ v₀ < 0 := hneg a (ball_subset_ball (min_le_right _ _) haZ.1) ⟨a, hZ₁ haZ.1⟩ rfl
    ⟨v₀, LinearMap.mem_ker.mpr hv₀h⟩ (fun h0 => hv₀ (congrArg Subtype.val h0))
    (ContinuousLinearMap.ext hker)
  exact lt_asymm h1 ((hball a (hZ₁ haZ.1)).2.2.2 v₀ (hZT haZ) hv₀h hv₀)

/-- In the situation of `exists_ball_isNowhereDense`, for a countable set `S` of vectors there is a
ball around `a₀` and a residual set such that, for each `a` in both, the vectors of `S` in `T a` are
multiples of `h`. -/
theorem exists_ball_residual {A V Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : A → V →L[ℝ] Y) (a₀ : A) (hP : ContDiffAt ℝ 1 P a₀)
    (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : V) (hh : q h h ≠ 0) (T : A → Submodule ℝ V)
    (hTh : ∀ᶠ a in 𝓝 a₀, h ∈ T a) (hTP : ∀ᶠ a in 𝓝 a₀, ∀ v ∈ T a, P a v = 0)
    (hTq : ∀ᶠ a in 𝓝 a₀, ∀ v ∈ T a, q v h = 0 → v ≠ 0 → 0 < q v v)
    (h₀ : ∀ v, v ≠ 0 → q v h = 0 → (∀ D, fderiv ℝ P a₀ D v = 0) → q v v < 0)
    {S : Set V} (hS : S.Countable) :
    ∃ r > 0, ∃ Good ∈ residual A, ∀ a ∈ ball a₀ r ∩ Good, ∀ v ∈ S, v ∈ T a →
      v ∈ Submodule.span ℝ {h} := by
  obtain ⟨r, hr, hN⟩ := exists_ball_isNowhereDense P a₀ hP q h hh T hTh hTP hTq h₀
  refine ⟨r, hr, ⋂ v ∈ {v ∈ S | v ∉ Submodule.span ℝ {h}}, {a | a ∈ ball a₀ r ∧ v ∈ T a}ᶜ, ?_, ?_⟩
  · refine (countable_bInter_mem (hS.mono (Set.sep_subset _ _))).mpr fun v hv => ?_
    exact (hN v hv.2).isMeagre
  · intro a ha v hv hva
    by_contra hvh
    exact Set.mem_iInter₂.mp ha.2 v ⟨hv, hvh⟩ ⟨ha.1, hva⟩

end HodgeAtoms
