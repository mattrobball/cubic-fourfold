module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The spectrum of a surjection of rings whose kernel has square zero is a surjective
square-zero thickening. -/
@[blueprint "dm_trivial_extension_thickening"]
theorem specMap_thickening_of_sq_zero {T C : CommRingCat.{u}} (π : T ⟶ C)
    (hs : Function.Surjective π.hom) (h : ∀ x y : T, π.hom x = 0 → π.hom y = 0 → x * y = 0) :
    HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening (Spec.map π) ∧
      Surjective (Spec.map π) := by
  have hsq : (RingHom.ker π.hom) ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    exact h x y hx hy
  refine ⟨(HodgeAtoms.Nodes.«def».c.square_zero_thickening.isSquareZeroThickening_iff _).2
    ⟨IsClosedImmersion.spec_of_surjective π hs, ?_⟩, ⟨fun x => ?_⟩⟩
  · rw [Scheme.Hom.ker_Spec_map, ← Scheme.IdealSheafData.ofIdealTop_pow, ← Ideal.map_pow, hsq,
      Ideal.map_bot]
    exact (Scheme.IdealSheafData.ofIdealTop_eq_bot_iff _).2 rfl
  · have hr : ∀ y : PrimeSpectrum T, y ∈ Set.range (PrimeSpectrum.comap π.hom) := by
      intro y
      rw [range_comap_of_surjective C π.hom hs, PrimeSpectrum.mem_zeroLocus]
      intro a ha
      exact y.isPrime.mem_of_pow_mem 2 (by
        rw [sq, h a a ha ha]; exact y.asIdeal.zero_mem)
    exact hr x

end HodgeAtoms
