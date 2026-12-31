module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Graded
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow

public section

open CategoryTheory TauCeti ContinuousAlternatingMap
open scoped Manifold ContDiff

namespace HodgeAtoms

section WedgePowerRepresentative

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- Casting a complexified real de Rham class across a degree equality. -/
theorem deRhamCast_ofReal {s t : ℕ} (h : s = t)
    (x : TauCeti.deRhamCohomology I M s) :
    LinearEquiv.cast (R := ℂ) (M := TauCeti.complexDeRhamCohomology I M) h
        (TauCeti.complexDeRhamCohomology.ofReal I s x) =
      TauCeti.complexDeRhamCohomology.ofReal I t
        (LinearEquiv.cast (R := ℝ) (M := TauCeti.deRhamCohomology I M) h x) := by
  cases h
  simp only [LinearEquiv.cast_refl, LinearEquiv.refl_apply]

/-- Casting a de Rham class represented by a closed form. -/
theorem deRhamCast_mk {s t : ℕ} (h : s = t) (φ : TauCeti.closedForms I M s)
    (ψ : TauCeti.closedForms I M t)
    (hψ : ψ.1 = LinearEquiv.cast (R := ℝ)
      (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) h φ.1) :
    LinearEquiv.cast (R := ℝ) (M := TauCeti.deRhamCohomology I M) h
        (TauCeti.deRhamCohomology.mk I s φ) =
      TauCeti.deRhamCohomology.mk I t ψ := by
  cases h
  simp only [LinearEquiv.cast_refl, LinearEquiv.refl_apply]
  rw [show φ = ψ from Subtype.ext hψ.symm]

/-- Wedging with a cast form on the left. -/
theorem smoothFormWedge_cast {s t l : ℕ} (h : s = t)
    (φ : TauCeti.SmoothForm I M ℝ s) (ψ : TauCeti.SmoothForm I M ℝ l) :
    TauCeti.SmoothForm.wedge
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) h φ) ψ =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q)
        (congrArg (· + l) h) (TauCeti.SmoothForm.wedge φ ψ) := by
  cases h
  simp only [LinearEquiv.cast_refl, LinearEquiv.refl_apply]

/-- Associativity of the smooth wedge up to casting. -/
theorem smoothFormWedge_assoc_cast {p q r : ℕ}
    (φ : TauCeti.SmoothForm I M ℝ p) (ψ : TauCeti.SmoothForm I M ℝ q)
    (χ : TauCeti.SmoothForm I M ℝ r) :
    TauCeti.SmoothForm.wedge (TauCeti.SmoothForm.wedge φ ψ) χ =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q)
        (Nat.add_assoc p q r).symm (TauCeti.SmoothForm.wedge φ (TauCeti.SmoothForm.wedge ψ χ)) := by
  ext y v
  rw [TauCeti.SmoothForm.cast_apply, TauCeti.SmoothForm.wedge_assoc_apply]

/-- The iterated complexified wedge by a real class `mk σ0c` applied to a complexified
real class is the complexification of the real wedge of the corresponding forms. -/
theorem complexifiedDeRhamWedgePower_ofReal_mk {q : ℕ} (σ0c : TauCeti.closedForms I M 2)
    (k : ℕ) (ψ : TauCeti.closedForms I M q) :
    HodgeAtoms.complexifiedDeRhamWedgePower 2 q (TauCeti.deRhamCohomology.mk I 2 σ0c) k
        (TauCeti.complexDeRhamCohomology.ofReal I q (TauCeti.deRhamCohomology.mk I q ψ)) =
      TauCeti.complexDeRhamCohomology.ofReal I (2 * k + q)
        (TauCeti.deRhamCohomology.mk I (2 * k + q)
          ⟨TauCeti.SmoothForm.wedge (σ0c.1.wedgePow k) ψ.1,
            TauCeti.SmoothForm.wedge_mem_closedForms
              (TauCeti.SmoothForm.wedgePow_mem_closedForms σ0c.2 k) ψ.2⟩) := by
  induction k with
  | zero =>
    rw [(HodgeAtoms.complexifiedDeRhamWedgePower_apply 2 q _ _).1, deRhamCast_ofReal]
    congr 1
    apply deRhamCast_mk
    have hform0 : TauCeti.SmoothForm.wedge (σ0c.1.wedgePow 0) ψ.1 =
        LinearEquiv.cast (R := ℝ)
          (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q) (Nat.zero_add q).symm ψ.1 := by
      rw [TauCeti.SmoothForm.wedgePow_zero_eq_ofFunction_one σ0c.1,
        TauCeti.SmoothForm.wedge_eq_smul_cast_wedge_comm]
      simp only [mul_zero, zero_mul, pow_zero, one_smul]
      have h1 : TauCeti.SmoothForm.wedge ψ.1 (TauCeti.SmoothForm.ofFunction 1) = ψ.1 := by
        have h := TauCeti.SmoothForm.wedge_smul_ofFunction_one ψ.1 (1 : ℝ)
        simpa using h
      rw [h1]
    exact hform0
  | succ k ih =>
    have happs := (HodgeAtoms.complexifiedDeRhamWedgePower_apply 2 q
      (TauCeti.deRhamCohomology.mk I 2 σ0c) (TauCeti.complexDeRhamCohomology.ofReal I q
        (TauCeti.deRhamCohomology.mk I q ψ))).2 k
    have hwedge : ∀ x : TauCeti.deRhamCohomology I M (2 * k + q),
        HodgeAtoms.complexifiedDeRhamWedge 2 (2 * k + q) (TauCeti.deRhamCohomology.mk I 2 σ0c)
            (TauCeti.complexDeRhamCohomology.ofReal I (2 * k + q) x) =
          TauCeti.complexDeRhamCohomology.ofReal I (2 + (2 * k + q))
            (TauCeti.deRhamCohomology.wedge I M 2 (2 * k + q)
              (TauCeti.deRhamCohomology.mk I 2 σ0c) x) := by
      intro x
      have h1 : TauCeti.complexDeRhamCohomology.ofReal I (2 * k + q) x =
          TauCeti.complexDeRhamCohomology.complexificationEquiv I (2 * k + q) (1 ⊗ₜ[ℝ] x) := by
        rw [TauCeti.complexDeRhamCohomology.complexificationEquiv_tmul, one_smul]
      rw [h1, HodgeAtoms.complexifiedDeRhamWedge_tmul, one_smul]
    rw [happs, ih, hwedge, TauCeti.deRhamCohomology.wedge_mk, deRhamCast_ofReal]
    congr 1
    apply deRhamCast_mk
    have hform : TauCeti.SmoothForm.wedge (σ0c.1.wedgePow (k + 1)) ψ.1 =
        LinearEquiv.cast (R := ℝ)
          (M := fun q : ℕ ↦ TauCeti.SmoothForm I M ℝ q)
          (show 2 + (2 * k + q) = 2 * (k + 1) + q by ring)
          (TauCeti.SmoothForm.wedge σ0c.1
            (TauCeti.SmoothForm.wedge (σ0c.1.wedgePow k) ψ.1)) := by
      rw [TauCeti.SmoothForm.wedgePow_succ,
        TauCeti.SmoothForm.wedge_eq_smul_cast_wedge_comm (σ0c.1.wedgePow k) σ0c.1]
      have hsign : ((-1 : ℝ) ^ (2 * k * 2)) = 1 := by
        rw [show (2 * k * 2) = (2 * k) + (2 * k) by ring, ← two_mul, pow_mul]
        simp
      rw [hsign, one_smul, smoothFormWedge_cast, smoothFormWedge_assoc_cast,
        LinearEquiv.cast_cast]
    exact hform

end WedgePowerRepresentative

end HodgeAtoms
