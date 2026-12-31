module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.divided_coordinates

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- On the common zero fibre, the divided coordinates for I vanish on J times I, and those for J vanish on I plus the square of J. -/
theorem coneSpecialization_residualDivision {R D : Type} [CommRing R] [CommRing D]
    (I J : Ideal R) :
    let B := (nestedIdeal I J).extendedReesAlgebra
    let u := tInv (nestedIdeal I J)
    let v := algebraMap I.extendedReesAlgebra B (tInv I)
    let ι := (algebraMap I.extendedReesAlgebra B).comp (algebraMap R I.extendedReesAlgebra)
    ∀ c : B →+* D, c u = 0 → c v = 0 →
      J * I ≤ (Ideal.span {v * u} * RingHom.ker c).comap ι ∧
      I ⊔ J ^ 2 ≤ (Ideal.span {u} * RingHom.ker c).comap ι := by
  intro B u v ι c hu hv
  obtain ⟨di, dj⟩ := coneSpecialization_dividedCoordinates I J
  have hj (b : R) (hb : b ∈ J) : c (ι b) = 0 := by
    obtain ⟨x, hx⟩ := dj b hb
    change u * x = ι b at hx
    rw [← hx, map_mul, hu, zero_mul]
  refine ⟨Ideal.mul_le.mpr ?_, sup_le ?_ ?_⟩
  · intro b hb a ha
    obtain ⟨x, hx⟩ := di a ha
    change v * (u * x) = ι a at hx
    apply Ideal.mem_comap.mpr
    refine Ideal.mem_span_singleton_mul.mpr ⟨ι b * x, RingHom.mem_ker.mpr
      (by rw [map_mul, hj b hb, zero_mul]), ?_⟩
    rw [mul_left_comm, mul_assoc v, hx, map_mul]
  · intro a ha
    obtain ⟨x, hx⟩ := di a ha
    apply Ideal.mem_comap.mpr
    refine Ideal.mem_span_singleton_mul.mpr ⟨v * x, RingHom.mem_ker.mpr
      (by rw [map_mul, hv, zero_mul]), ?_⟩
    exact (mul_left_comm u v x).trans hx
  · rw [pow_two]
    apply Ideal.mul_le.mpr
    intro b hb a ha
    obtain ⟨x, hx⟩ := dj a ha
    change u * x = ι a at hx
    apply Ideal.mem_comap.mpr
    refine Ideal.mem_span_singleton_mul.mpr ⟨ι b * x, RingHom.mem_ker.mpr
      (by rw [map_mul, hj b hb, zero_mul]), ?_⟩
    rw [mul_left_comm, hx, map_mul]

end HodgeAtoms.Stack
