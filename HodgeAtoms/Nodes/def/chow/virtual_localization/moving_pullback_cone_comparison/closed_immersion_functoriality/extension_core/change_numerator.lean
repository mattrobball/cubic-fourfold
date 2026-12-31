module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- A linear change of numerators modulo an ideal gives the same change of divided coordinates after evaluation if the residual ideal divides into the kernel. -/
theorem coneSpecialization_changeNumerator {R B D σ : Type}
    [CommRing R] [CommRing B] [IsDomain B] [CommRing D] [Fintype σ]
    (ι : R →+* B) (c : B →+* D) (d : B) (hd : d ≠ 0)
    (L : Ideal R) (hl : L ≤ (Ideal.span {d} * RingHom.ker c).comap ι)
    (a : σ → R) (b : R) (x : σ → B) (y : B)
    (hx : ∀ i, d * x i = ι (a i)) (hy : d * y = ι b)
    (coeff : σ → R) (he : b - ∑ i, coeff i * a i ∈ L) :
    c y = ∑ i, c (ι (coeff i)) * c (x i) := by
  obtain ⟨z, hz, heq⟩ := Ideal.mem_span_singleton_mul.mp (Ideal.mem_comap.mp (hl he))
  have h : y - ∑ i, ι (coeff i) * x i = z := by
    apply mul_left_cancel₀ hd
    rw [heq, map_sub, map_sum, mul_sub, hy, Finset.mul_sum]
    exact congrArg (ι b - ·) (Finset.sum_congr rfl fun i _ => by
      rw [map_mul, mul_left_comm, hx])
  have := congrArg c h
  rw [map_sub, map_sum, RingHom.mem_ker.mp hz, sub_eq_zero] at this
  simpa only [map_mul] using this

end HodgeAtoms.Stack
