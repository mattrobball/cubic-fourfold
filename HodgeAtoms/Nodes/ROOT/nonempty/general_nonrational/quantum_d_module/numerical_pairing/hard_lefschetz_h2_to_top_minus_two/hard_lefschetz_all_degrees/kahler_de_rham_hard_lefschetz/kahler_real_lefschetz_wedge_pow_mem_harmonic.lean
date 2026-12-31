module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.kahler_real_lefschetz_mem_harmonic
import SymplecticGeometry.Algebra.GradedMonoid
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Graded
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow

public section

universe u v

open TauCeti Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- On a compact Hausdorff complex manifold, left wedge by any power of a Kähler form preserves
real de Rham harmonic forms in every degree whose sum with twice the power is at most the real
dimension. The metric and orientation are the canonical ones from the Kähler form. -/
@[blueprint "kahler_real_lefschetz_wedge_pow_mem_harmonic"]
theorem kahlerRealLefschetz_wedgePow_mem_harmonic
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {X : Type v} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [CompactSpace X]
    (σ : SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E X)) :
    letI : IsManifold 𝓘(ℝ, E) ∞ X := IsManifold.of_le (n := ω) le_top
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    ∀ (q j : ℕ) (hj : 2 * j + q ≤ 2 * Module.finrank ℂ E)
      (α : SmoothForm 𝓘(ℝ, E) X ℝ q)
      (_hα : α ∈ harmonicForms (complexManifoldOrientation E X)
        (Nat.add_sub_of_le (show q ≤ 2 * Module.finrank ℂ E by omega))),
      SmoothForm.wedge (σ.wedgePow j) α ∈
        harmonicForms (complexManifoldOrientation E X) (Nat.add_sub_of_le hj) := by
  intro q j hj α hα
  let : IsManifold 𝓘(ℝ, E) ∞ X := IsManifold.of_le (n := ω) le_top
  let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.compatible.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let o := complexManifoldOrientation E X
  have hB0 (β : SmoothForm 𝓘(ℝ, E) X ℝ q) (d : ℕ) (hd : (2 * 0) + q = d) :
      LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm 𝓘(ℝ, E) X ℝ t) hd
          (SmoothForm.wedge (σ.wedgePow 0) β) =
        LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm 𝓘(ℝ, E) X ℝ t)
          (show q = d by omega) β := by
    apply DirectSum.of_injective (β := fun t ↦ SmoothForm 𝓘(ℝ, E) X ℝ t)
    rw [DirectSum.of_linearEquivCast, DirectSum.of_linearEquivCast]
    rw [← SmoothForm.of_mul_of_eq_of_wedge, ← SmoothForm.of_pow_eq_of_wedgePow,
      pow_zero, one_mul]
  have hBsucc (i : ℕ) (β : SmoothForm 𝓘(ℝ, E) X ℝ q) (d : ℕ)
      (hd : (2 * (i + 1)) + q = d) (he : 2 + ((2 * i) + q) = d) :
      LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm 𝓘(ℝ, E) X ℝ t) hd
          (SmoothForm.wedge (σ.wedgePow (i + 1)) β) =
        LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm 𝓘(ℝ, E) X ℝ t) he
          (SmoothForm.wedge σ (SmoothForm.wedge (σ.wedgePow i) β)) := by
    apply DirectSum.of_injective (β := fun t ↦ SmoothForm 𝓘(ℝ, E) X ℝ t)
    rw [DirectSum.of_linearEquivCast, DirectSum.of_linearEquivCast]
    rw [← SmoothForm.of_mul_of_eq_of_wedge, ← SmoothForm.of_mul_of_eq_of_wedge,
      ← SmoothForm.of_pow_eq_of_wedgePow, ← SmoothForm.of_mul_of_eq_of_wedge,
      ← SmoothForm.of_pow_eq_of_wedgePow, pow_succ', mul_assoc]
  have hBharm : ∀ (j' : ℕ) (hj' : 2 * j' + q ≤ 2 * Module.finrank ℂ E)
      (β : SmoothForm 𝓘(ℝ, E) X ℝ q)
      (hβ : β ∈ harmonicForms o
        (Nat.add_sub_of_le (show q ≤ 2 * Module.finrank ℂ E by omega))),
      SmoothForm.wedge (σ.wedgePow j') β ∈
        harmonicForms o (Nat.add_sub_of_le hj') := by
    intro j'
    induction j' with
    | zero =>
      intro _ β hβ
      have hβcast : ∀ d (hd : q = d)
          (hmd : d + (2 * Module.finrank ℂ E - d) = 2 * Module.finrank ℂ E),
          LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm 𝓘(ℝ, E) X ℝ t) hd β ∈
            harmonicForms o hmd := by
        intro d hd hmd
        subst d
        exact hβ
      have hz : ∀ d (hd : (2 * 0) + q = d)
          (hmd : d + (2 * Module.finrank ℂ E - d) = 2 * Module.finrank ℂ E),
          LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm 𝓘(ℝ, E) X ℝ t) hd
              (SmoothForm.wedge (σ.wedgePow 0) β) ∈
            harmonicForms o hmd := by
        intro d hd hmd
        subst d
        rw [hB0 β ((2 * 0) + q) rfl]
        exact hβcast ((2 * 0) + q) (by omega) hmd
      exact hz ((2 * 0) + q) rfl (by omega)
    | succ j' ih =>
      intro hj' β hβ
      have hBj := ih (by omega) β hβ
      have hstep := kahlerRealLefschetz_mem_harmonic σ hσ (2 * j' + q) (by omega)
        (SmoothForm.wedge (σ.wedgePow j') β) hBj
      have htrans : ∀ d (hd : 2 + ((2 * j') + q) = d)
          (hmd : d + (2 * Module.finrank ℂ E - d) = 2 * Module.finrank ℂ E),
          LinearEquiv.cast (R := ℝ) (M := fun t ↦ SmoothForm 𝓘(ℝ, E) X ℝ t) hd
              (SmoothForm.wedge σ (SmoothForm.wedge (σ.wedgePow j') β)) ∈
            harmonicForms o hmd := by
        intro d hd hmd
        subst d
        exact hstep
      have he : 2 + ((2 * j') + q) = 2 * (j' + 1) + q := by omega
      have key := htrans (2 * (j' + 1) + q) he (by omega)
      rw [← hBsucc j' β (2 * (j' + 1) + q) rfl he] at key
      exact key
  exact hBharm j hj α hα

end HodgeAtoms
