module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Data.Int.Range
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

namespace HodgeAtoms

/-- The shifted restriction as a Laurent germ in the normal root at h = 0,
before taking the constant term for Kirwan evaluation. -/
@[blueprint "fixed_divisor_shifted_kirwan_germ"]
noncomputable def fixedDivisorShiftedKirwanGerm
    {R : Type*} [CommRing R] [Algebra ℚ R] (z : Rˣ)
    (p : Polynomial R) (a : ℕ+ →₀ R) (n : ℤ) : LaurentSeries R := by
  let factor (j : ℤ) : (LaurentSeries R)ˣ := by
    by_cases hj : j = 0
    · exact Units.mkOfMulEqOne (HahnSeries.single 1 1) (HahnSeries.single (-1) 1)
        (by simp [HahnSeries.single_mul_single, HahnSeries.single_zero_one])
    · let zj := Units.map (algebraMap ℚ R).toMonoidHom
          (Units.mk0 (j : ℚ) (by exact_mod_cast hj)) * z
      let s : PowerSeries R := PowerSeries.C (zj : R) + PowerSeries.X
      let v := Units.mkOfMulEqOne s (PowerSeries.invOfUnit s zj)
        (PowerSeries.mul_invOfUnit _ _ (by simp [s]))
      exact Units.map (HahnSeries.ofPowerSeries ℤ R).toMonoidHom v
  let translated := p.eval₂ HahnSeries.C (factor n : LaurentSeries R) +
    a.sum (fun k b => HahnSeries.C b * (↑((factor (n + k.val))⁻¹) : LaurentSeries R))
  exact (iritaniChernMultiplier factor n : LaurentSeries R) * translated

end HodgeAtoms
