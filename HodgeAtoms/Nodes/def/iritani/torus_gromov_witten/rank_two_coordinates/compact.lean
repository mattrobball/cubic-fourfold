module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Compactness.Compact

public noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace HodgeAtoms

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- The finite complex Borel approximation of a compact space with an action of a finite torus
is compact. -/
theorem compactSpace_torusBorelApproximation (ι A : Type) [Finite ι] [TopologicalSpace A]
    [CompactSpace A] [MulAction (ι → ℂˣ) A] (s : ℕ) :
    CompactSpace (torusBorelApproximation ι A s) := by
  change CompactSpace (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι s) A)
  let Sph := Metric.sphere (0 : Fin (s + 1) → ℂ) 1
  have hsphere : ∀ w : Sph, (w.1 : Fin (s + 1) → ℂ) ≠ 0 := by
    intro w hw
    have hnorm : ‖(w.1 : Fin (s + 1) → ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [hw, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hlift_cont : Continuous (fun w : ι → Sph =>
      (fun i => (⟨(w i).1, hsphere (w i)⟩ : 𝔼[s])) : (ι → Sph) → TorusVectors ι s) := by
    apply continuous_pi
    intro i
    exact Continuous.subtype_mk
      (continuous_subtypeVal.comp (continuous_apply i)) (fun w => hsphere (w i))
  let g : (ι → Sph) × A → TorusVectors ι s × A := fun p =>
    ((fun i => (⟨(p.1 i).1, hsphere (p.1 i)⟩ : 𝔼[s])), p.2)
  have hg : Continuous g :=
    (hlift_cont.comp continuous_fst).prodMk continuous_snd
  let F : (ι → Sph) × A → TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι s) A :=
    fun p => TauCeti.BalancedProduct.mk (ι → ℂˣ)
      (fun i => (⟨(p.1 i).1, hsphere (p.1 i)⟩ : 𝔼[s])) p.2
  have hF_cont : Continuous F := continuous_quotient_mk'.comp hg
  have hF_surj : Function.Surjective F := by
    intro x
    induction x using TauCeti.BalancedProduct.ind with
    | h v a =>
      let r : ι → ℝ := fun i => ‖(v i).val‖
      have hr : ∀ i, 0 < r i := fun i => norm_pos_iff.mpr (v i).2
      let t : ι → ℂˣ := fun i => Units.mk0 (((r i)⁻¹ : ℝ) : ℂ) (by
        exact_mod_cast (inv_ne_zero (ne_of_gt (hr i))))
      have htnorm : ∀ i, ‖((t i : ℂ))‖ = (r i)⁻¹ := by
        intro i
        rw [show (t i : ℂ) = (((r i)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr i))]
      have hwnorm : ∀ i, ‖((t • v) i).val‖ = 1 := by
        intro i
        have hi : (t • v) i = t i • v i := torusVectors_smul_apply s t v i
        rw [hi]
        change ‖(t i : ℂ) • (v i).val‖ = 1
        rw [norm_smul, htnorm i]
        dsimp [r]
        exact inv_mul_cancel₀ (ne_of_gt (hr i))
      let w : ι → Sph := fun i => ⟨((t • v) i).val, by
        rw [mem_sphere_zero_iff_norm]
        exact hwnorm i⟩
      refine ⟨(w, t • a), ?_⟩
      have hfirst : (fun i => (⟨(w i).1, hsphere (w i)⟩ : 𝔼[s])) = t • v := by
        funext i
        apply Subtype.ext
        rfl
      change TauCeti.BalancedProduct.mk (ι → ℂˣ)
        (fun i => (⟨(w i).1, hsphere (w i)⟩ : 𝔼[s])) (t • a) =
        TauCeti.BalancedProduct.mk (ι → ℂˣ) v a
      rw [hfirst]
      exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨t, rfl, rfl⟩
  have hrange : Set.range F = Set.univ := Set.range_eq_univ.mpr hF_surj
  refine isCompact_univ_iff.1 ?_
  rw [← hrange]
  exact isCompact_range hF_cont

end HodgeAtoms
