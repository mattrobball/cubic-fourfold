module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# The lattice vector of valuations of a point of a torus

A point of a split torus with values in the fraction field of a discrete valuation ring has a
lattice vector whose pairing with a character is the valuation of the character at the point.
-/

public section

namespace HodgeAtoms

open IsDedekindDomain IsDiscreteValuationRing

/-- For a homomorphism `u` from the characters of a lattice `N` to the units of the fraction field
of a discrete valuation ring `A`, there is a vector `n` of `N` such that `u m` lies in `A` exactly
when `m n` is nonnegative. -/
theorem exists_lattice_vector_of_valuation {N : Type*} [AddCommGroup N] [Module.Finite ℤ N]
    [Module.Free ℤ N] (A : Type*) {K : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    (u : Multiplicative (N →+ ℤ) →* K) :
    ∃ n : N, ∀ m : N →+ ℤ, 0 ≤ m n ↔ ∃ a : A, algebraMap A K a = u (.ofAdd m) := by
  let v := (maximalIdeal A).valuation K
  have hu (m : N →+ ℤ) : u (.ofAdd m) ≠ 0 := ((Group.isUnit (Multiplicative.ofAdd m)).map u).ne_zero
  have hv (m : N →+ ℤ) : v (u (.ofAdd m)) ≠ 0 := (Valuation.ne_zero_iff v).2 (hu m)
  let w : Module.Dual ℤ (Module.Dual ℤ N) := AddMonoidHom.toIntLinearMap
    { toFun := fun m => -WithZero.log (v (u (.ofAdd (LinearMap.toAddMonoidHom m))))
      map_zero' := by
        have : (LinearMap.toAddMonoidHom (0 : Module.Dual ℤ N)) = 0 := rfl
        rw [this, ofAdd_zero, map_one, map_one, WithZero.log_one, neg_zero]
      map_add' := fun m m' => by
        have : (LinearMap.toAddMonoidHom (m + m')) =
          LinearMap.toAddMonoidHom m + LinearMap.toAddMonoidHom m' := rfl
        rw [this, ofAdd_add, map_mul, map_mul, WithZero.log_mul (hv _) (hv _), neg_add] }
  refine ⟨(Module.evalEquiv ℤ N).symm w, fun m => ?_⟩
  have h1 : m ((Module.evalEquiv ℤ N).symm w) = -WithZero.log (v (u (.ofAdd m))) :=
    Module.apply_evalEquiv_symm_apply (R := ℤ) (M := N) m.toIntLinearMap w
  have h2 : 0 ≤ m ((Module.evalEquiv ℤ N).symm w) ↔ v (u (.ofAdd m)) ≤ 1 := by
    rw [h1, neg_nonneg, ← WithZero.log_one, WithZero.log_le_log (hv m) one_ne_zero]
  rw [h2]
  refine ⟨fun h => exists_lift_of_le_one h, ?_⟩
  rintro ⟨a, ha⟩
  rw [← ha]
  exact HeightOneSpectrum.valuation_le_one _ a

end HodgeAtoms
