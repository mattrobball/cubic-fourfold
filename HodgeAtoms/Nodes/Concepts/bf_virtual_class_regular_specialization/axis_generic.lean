module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_open
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundleInjective.AffineLineFibreStalk
import StacksFrontier.AlgebraicGeometry.Scheme.SpecStalkHeight
import TauCeti.RingTheory.Ideal.Height
import TauCeti.Topology.Sober
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace HodgeAtoms.Stack

/-- At a generic point of the saturated axis the surviving parameter
is invertible and the ambient point has codimension one. -/
theorem regularSpecialization_axisGeneric {R A : CommRingCat.{0}} [IsNoetherianRing R]
    (φ : R ⟶ A) [IsClosedImmersion (Spec.map φ)] (surj : Function.Surjective φ.hom)
    (g s : R) (hs : φ s = 0) (hs' : s ∈ nonZeroDivisors R)
    (hg : φ g ∈ nonZeroDivisors A)
    (ht : ∀ f : R, φ f = 0 → ∃ n : ℕ, g ^ n * f ∈ Ideal.span {s})
    (z : Spec A) (hz : z ∈ genericPoints (Spec A)) :
    let y := Spec.map φ z
    IsUnit (((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ y trivial) g) ∧ coheight y = 1 := by
  intro y
  have hmin : z.asIdeal ∈ minimalPrimes A := by
    refine ⟨⟨z.isPrime, bot_le⟩, ?_⟩
    intro P hP hp
    let t : Spec A := ⟨P, hP.1⟩
    have htz : t ⤳ z := (PrimeSpectrum.le_iff_specializes _ _).mp hp
    exact le_of_eq (congrArg (fun v : Spec A => v.asIdeal) ((TauCeti.mem_genericPoints_iff.mp hz) t htz).symm)
  have hgy : g ∉ y.asIdeal := fun h =>
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hmin) h hg
  refine ⟨(Stacks.Chow.isUnit_germ_ΓSpecIso_inv_iff y g).mpr hgy, ?_⟩
  have hy : y.asIdeal ∈ (Ideal.span {s}).minimalPrimes := by
    refine ⟨⟨y.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr ?_⟩, ?_⟩
    · change φ s ∈ z.asIdeal
      rw [hs]
      exact Ideal.zero_mem _
    intro P hP hp
    let t : Spec R := ⟨P, hP.1⟩
    have ht' := regularSpecialization_axisOpen φ surj g s hs ht t
      ((Stacks.Chow.isUnit_germ_ΓSpecIso_inv_iff t g).mpr (fun h => hgy (hp h)))
    have hm : t ∈ Set.range (Spec.map φ) := ht'.mpr fun h =>
      (Stacks.Chow.isUnit_germ_ΓSpecIso_inv_iff t s).mp h ((Ideal.span_singleton_le_iff_mem _).mp hP.2)
    obtain ⟨w, hw⟩ := hm
    have hty : t ⤳ y := (PrimeSpectrum.le_iff_specializes _ _).mp hp
    rw [← hw] at hty
    have hwz : w ⤳ z := (Spec.map φ).isClosedEmbedding.isInducing.specializes_iff.mp hty
    rw [TauCeti.mem_genericPoints_iff.mp hz w hwz] at hw
    exact le_of_eq (congrArg (fun v : Spec R => v.asIdeal) hw)
  have height := Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton
    (fun _ h h' => Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h) h' hs') hy
  have h := Stacks.AlgebraicGeometry.ringKrullDim_stalk_spec R y
  rw [ringKrullDim_stalk_eq_coheight, height] at h
  exact_mod_cast h

end HodgeAtoms.Stack
