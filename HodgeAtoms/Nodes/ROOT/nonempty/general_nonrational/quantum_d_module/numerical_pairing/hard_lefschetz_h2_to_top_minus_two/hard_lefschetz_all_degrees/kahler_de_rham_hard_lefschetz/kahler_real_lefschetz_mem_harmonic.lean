module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Identities
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable

public section

universe u v

open TauCeti Bundle
open scoped Manifold ContDiff RealInnerProductSpace TauCeti.ComplexManifold

namespace HodgeAtoms

/-- On a compact Hausdorff complex manifold, left wedge by a Kähler form preserves real de Rham
harmonic forms in every degree whose sum with 2 is at most the real dimension. The metric is the
one determined by the Kähler form and the canonical complex structure, and the orientation is the
canonical complex orientation. -/
@[blueprint "kahler_real_lefschetz_mem_harmonic"]
theorem kahlerRealLefschetz_mem_harmonic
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
    ∀ (k : ℕ) (hk : 2 + k ≤ 2 * Module.finrank ℂ E)
      (α : SmoothForm 𝓘(ℝ, E) X ℝ k)
      (_hα : α ∈ harmonicForms (complexManifoldOrientation E X)
        (Nat.add_sub_of_le (show k ≤ 2 * Module.finrank ℂ E by omega))),
      SmoothForm.wedge σ α ∈
        harmonicForms (complexManifoldOrientation E X) (Nat.add_sub_of_le hk) := by
  intro k hk α _hα
  let : IsManifold 𝓘(ℝ, E) ∞ X := IsManifold.of_le (n := ω) le_top
  let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.compatible.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let I := 𝓘(ℝ, E)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  let o := complexManifoldOrientation E X
  let m := 2 * Module.finrank ℂ E
  have hJ : J.IsIntegrable := SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold
  have hmetric (x : X) (v w : TangentSpace I x) : ⟪v, w⟫ = σ.eval₂ x v (J x w) :=
    hσ.compatible.metric_inner x v w
  have hr : k + 2 ≤ m := by omega
  have hL : σ.lefschetz α ∈ harmonicForms o (Nat.add_sub_of_le hr) := by
    have hdeg : k ≤ m := by omega
    have hd := (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp
      (harmonicForms_le_closedForms o (Nat.add_sub_of_le hdeg) _hα)
    have hJα := SmoothForm.realAlternatingDerivation_mem_harmonicForms o hJ hσ.isClosed hmetric
      (Nat.add_sub_of_le hdeg) _hα
    have hdJ := (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp
      (harmonicForms_le_closedForms o (Nat.add_sub_of_le hdeg) hJα)
    have hdL : mextDerivₗ I (k + 2) (σ.lefschetz α) = 0 := by
      rw [σ.mextDerivₗ_lefschetz hσ.isClosed, hd, _root_.map_zero]
    cases k with
    | zero =>
      exact (mem_harmonicForms_add_one_iff o (Nat.add_sub_of_le hr) (σ.lefschetz α)).mpr
        ⟨hdL, by
          rw [SmoothTwoForm.codifferential_lefschetz o hJ hσ.isClosed hmetric
              (Nat.add_sub_of_le hr), hd, _root_.map_zero]⟩
    | succ k =>
      refine (mem_harmonicForms_add_one_iff o (Nat.add_sub_of_le hr) (σ.lefschetz α)).mpr
        ⟨hdL, ?_⟩
      have hcomm := SmoothTwoForm.lefschetz_codifferential_sub o hJ hσ.isClosed hmetric
        (Nat.add_sub_of_le hdeg) (Nat.add_sub_of_le hr) α
      rw [codifferential_eq_zero_of_mem_harmonicForms o (Nat.add_sub_of_le hdeg) _hα,
        _root_.map_zero, hd, _root_.map_zero, hdJ, sub_zero, neg_zero, zero_sub,
        neg_eq_zero] at hcomm
      exact hcomm
  have hcast (d : ℕ) (hd : k + 2 = d) (hmd : d + (m - d) = m) :
      (LinearEquiv.cast (R := ℝ) (M := fun j ↦ SmoothForm I X ℝ j) hd) (σ.lefschetz α) ∈
        harmonicForms o hmd := by
    subst d
    exact hL
  have hswap :
      (LinearEquiv.cast (R := ℝ) (M := fun j ↦ SmoothForm I X ℝ j) (Nat.add_comm k 2))
        (σ.lefschetz α) = SmoothForm.wedge σ α := by
    rw [SmoothTwoForm.lefschetz_apply]
    have h := SmoothForm.wedge_eq_smul_cast_wedge_comm σ α
    rw [show (-1 : ℝ) ^ (2 * k) = 1 from Even.neg_one_pow (even_two_mul k), one_smul] at h
    exact h.symm
  have hleft := hcast (2 + k) (Nat.add_comm k 2) (Nat.add_sub_of_le hk)
  rw [hswap] at hleft
  exact hleft

end HodgeAtoms
