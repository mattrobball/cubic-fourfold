module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_kernel
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundleInjective.AffineLineFibreStalk

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

/-- Away from the other parameter a saturated axis has exactly the
points at which its parameter is not invertible. -/
theorem regularSpecialization_axisOpen {R A : CommRingCat.{0}} (φ : R ⟶ A)
    (surj : Function.Surjective φ.hom) (g s : R) (hs : φ s = 0)
    (ht : ∀ f : R, φ f = 0 → ∃ n : ℕ, g ^ n * f ∈ Ideal.span {s})
    (y : Spec R) :
    let ρ := (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ y trivial
    IsUnit (ρ g) → (y ∈ Set.range (Spec.map φ) ↔ ¬ IsUnit (ρ s)) := by
  intro ρ
  simp only [ρ, Stacks.Chow.isUnit_germ_ΓSpecIso_inv_iff, not_not]
  intro hg
  change y ∈ Set.range (PrimeSpectrum.comap φ.hom) ↔ _
  rw [range_comap_of_surjective A φ.hom surj]
  change RingHom.ker φ.hom ≤ y.asIdeal ↔ s ∈ y.asIdeal
  refine ⟨fun h => h (RingHom.mem_ker.mpr hs), fun h f hf => ?_⟩
  obtain ⟨n, hn⟩ := ht f (RingHom.mem_ker.mp hf)
  exact (y.isPrime.mem_or_mem ((Ideal.span_singleton_le_iff_mem y.asIdeal).mpr h hn)).resolve_left
    (fun hpow => hg (y.isPrime.mem_of_pow_mem _ hpow))

end HodgeAtoms.Stack
