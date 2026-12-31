module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power
public import Mathlib.Topology.Connected.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.kahler_harmonic_wedge_pow_bijective
import SymplecticGeometry.Algebra.GradedMonoid
import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Graded
import Mathlib.LinearAlgebra.TensorProduct.Tower

public section

universe u v

open TauCeti Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold TensorProduct

namespace HodgeAtoms

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
variable {X : Type v} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ω X]

/-- On a compact Kähler manifold of complex dimension `n`, wedging `k` times by the
fundamental class is bijective from complex de Rham degree `n - k` to `n + k`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz"]
theorem kahlerDeRhamHardLefschetz (n : ℕ) (hn : Module.finrank ℂ E = n)
    [CompactSpace X] [ConnectedSpace X] [T2Space X] [SecondCountableTopology X]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hn2 : 2 ≤ n) (k : ℕ) (hk : k ≤ n) :
    letI : IsManifold 𝓘(ℝ, E) 2 X :=
      IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
    let a := TauCeti.deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨σ, (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero (I := 𝓘(ℝ, E)) σ).2
        ((TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).1 hσ.isClosed)⟩
    let degree : 2 * k + (n - k) = n + k := by omega
    let reindex := LinearEquiv.cast (R := ℂ)
      (M := TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) X) degree
    Function.Bijective (reindex.toLinearMap.comp
      (complexifiedDeRhamWedgePower 2 (n - k) a k)) := by
  dsimp only
  let : IsManifold 𝓘(ℝ, E) 2 X :=
    IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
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
  obtain ⟨e, he⟩ := kahlerHarmonicWedgePow_bijective n hn σ hσ k hk
  let Cq := (LinearEquiv.baseChange ℝ ℂ _ _
    (harmonicForms.deRhamCohomologyEquiv o hq)).trans
      (complexDeRhamCohomology.complexificationEquiv (M := X) 𝓘(ℝ, E) q)
  let Cr := (LinearEquiv.baseChange ℝ ℂ _ _
    (harmonicForms.deRhamCohomologyEquiv o hr)).trans
      (complexDeRhamCohomology.complexificationEquiv (M := X) 𝓘(ℝ, E) r)
  let eC := LinearEquiv.baseChange ℝ ℂ _ _ e
  let ωclosed : closedForms 𝓘(ℝ, E) X 2 :=
    ⟨σ, (mem_closedForms_iff_mextDerivₗ_eq_zero (I := 𝓘(ℝ, E)) σ).2
      ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).1 hσ.isClosed)⟩
  let a := deRhamCohomology.mk 𝓘(ℝ, E) 2 ωclosed
  let L := complexifiedDeRhamWedgePower 2 q a k
  let I := 𝓘(ℝ, E)
  -- Reindex a closed representative and its complexified class together.
  have transport {s t : ℕ} (h : s = t) (β : closedForms I X s) (z : ℂ) :
      ∃ γ : closedForms I X t,
        γ.val = LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm I X ℝ d) h β.val ∧
        complexDeRhamCohomology.complexificationEquiv I t (z ⊗ₜ[ℝ] deRhamCohomology.mk I t γ) =
          LinearEquiv.cast (R := ℂ) (M := complexDeRhamCohomology I X) h
            (complexDeRhamCohomology.complexificationEquiv I s (z ⊗ₜ[ℝ] deRhamCohomology.mk I s β)) := by
    subst t
    exact ⟨β, rfl, rfl⟩
  have wedgeZero (β : SmoothForm I X ℝ q) (d : ℕ) (hd : (2 * 0) + q = d) :
      LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm I X ℝ t) hd
          (SmoothForm.wedge (σ.wedgePow 0) β) =
        LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm I X ℝ t)
          (show q = d by omega) β := by
    apply DirectSum.of_injective (β := fun t ↦ SmoothForm I X ℝ t)
    rw [DirectSum.of_linearEquivCast, DirectSum.of_linearEquivCast]
    rw [← SmoothForm.of_mul_of_eq_of_wedge, ← SmoothForm.of_pow_eq_of_wedgePow,
      pow_zero, one_mul]
  have wedgeSucc (i : ℕ) (β : SmoothForm I X ℝ q) (d : ℕ)
      (hd : (2 * (i + 1)) + q = d) (he : 2 + ((2 * i) + q) = d) :
      LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm I X ℝ t) hd
          (SmoothForm.wedge (σ.wedgePow (i + 1)) β) =
        LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm I X ℝ t) he
          (SmoothForm.wedge σ (SmoothForm.wedge (σ.wedgePow i) β)) := by
    apply DirectSum.of_injective (β := fun t ↦ SmoothForm I X ℝ t)
    rw [DirectSum.of_linearEquivCast, DirectSum.of_linearEquivCast]
    rw [← SmoothForm.of_mul_of_eq_of_wedge, ← SmoothForm.of_mul_of_eq_of_wedge,
      ← SmoothForm.of_pow_eq_of_wedgePow, ← SmoothForm.of_mul_of_eq_of_wedge,
      ← SmoothForm.of_pow_eq_of_wedgePow, pow_succ', mul_assoc]
  -- Compute the iterated action on the class of a closed real form.
  have wedgeClass (z : ℂ) (α : closedForms I X q) (j : ℕ) :
      ∃ β : closedForms I X (2 * j + q),
        β.val = SmoothForm.wedge (σ.wedgePow j) α.val ∧
        complexifiedDeRhamWedgePower 2 q a j
            (complexDeRhamCohomology.complexificationEquiv I q
              (z ⊗ₜ[ℝ] deRhamCohomology.mk I q α)) =
          complexDeRhamCohomology.complexificationEquiv I (2 * j + q)
            (z ⊗ₜ[ℝ] deRhamCohomology.mk I (2 * j + q) β) := by
    let b := complexDeRhamCohomology.complexificationEquiv I q
      (z ⊗ₜ[ℝ] deRhamCohomology.mk I q α)
    induction j with
    | zero =>
      obtain ⟨β, hβ, hclass⟩ := transport (Nat.zero_add q).symm α z
      exact ⟨β, hβ.trans (wedgeZero α.val (2 * 0 + q) rfl).symm,
        (complexifiedDeRhamWedgePower_apply 2 q a b).1.trans hclass.symm⟩
    | succ j ih =>
      obtain ⟨β, hβ, hclass⟩ := ih
      let φ : closedForms I X (2 + (2 * j + q)) :=
        ⟨SmoothForm.wedge σ β.val, SmoothForm.wedge_mem_closedForms ωclosed.property β.property⟩
      have hd : 2 + (2 * j + q) = 2 * (j + 1) + q := by omega
      obtain ⟨γ, hγ, hγclass⟩ := transport hd φ z
      refine ⟨γ, hγ.trans ?_, ?_⟩
      · change LinearEquiv.cast (R := ℝ) (M := fun d ↦ SmoothForm I X ℝ d) hd
          (SmoothForm.wedge σ β.val) = _
        rw [hβ]
        exact (wedgeSucc j α.val (2 * (j + 1) + q) rfl hd).symm
      · have hstep :
            complexifiedDeRhamWedge 2 (2 * j + q) a (complexifiedDeRhamWedgePower 2 q a j b) =
              complexDeRhamCohomology.complexificationEquiv I (2 + (2 * j + q))
                (z ⊗ₜ[ℝ] deRhamCohomology.mk I (2 + (2 * j + q)) φ) := by
          rw [hclass, complexifiedDeRhamWedge_tmul,
            complexDeRhamCohomology.complexificationEquiv_tmul]
          change z • complexDeRhamCohomology.ofReal I _
            (deRhamCohomology.wedge I X 2 _ (deRhamCohomology.mk I 2 ωclosed)
              (deRhamCohomology.mk I _ β)) = _
          rw [deRhamCohomology.wedge_mk]
        exact ((complexifiedDeRhamWedgePower_apply 2 q a b).2 j).trans
          ((congrArg (LinearEquiv.cast (R := ℂ) (M := complexDeRhamCohomology I X) hd)
            hstep).trans hγclass.symm)
  have hComm (t : ℂ ⊗[ℝ] ↥(harmonicForms o hq)) : L (Cq t) = Cr (eC t) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [Cq.map_add, L.map_add, eC.map_add, Cr.map_add, hx, hy]
    | tmul z α =>
      simp only [Cq, Cr, eC, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
        harmonicForms.deRhamCohomologyEquiv_apply, harmonicForms.toDeRhamCohomology_apply]
      let αclosed : closedForms I X q :=
        ⟨α.val, harmonicForms_le_closedForms o hq α.property⟩
      let βclosed : closedForms I X r :=
        ⟨(e α).val, harmonicForms_le_closedForms o hr (e α).property⟩
      obtain ⟨β, hβ, hclass⟩ := wedgeClass z αclosed k
      have hβclosed : β = βclosed := Subtype.ext (hβ.trans (he α).symm)
      exact hclass.trans (congrArg
        (fun γ : closedForms I X r ↦ complexDeRhamCohomology.complexificationEquiv I r
          (z ⊗ₜ[ℝ] deRhamCohomology.mk I r γ)) hβclosed)
  have hL : L = (Cq.symm.trans (eC.trans Cr)).toLinearMap := by
    apply LinearMap.ext
    intro x
    simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply] using hComm (Cq.symm x)
  have hBij : Function.Bijective L := hL ▸ (Cq.symm.trans (eC.trans Cr)).bijective
  exact (LinearEquiv.cast (R := ℂ)
    (M := complexDeRhamCohomology 𝓘(ℝ, E) X)
    (show r = n + k by omega)).bijective.comp hBij

end HodgeAtoms
