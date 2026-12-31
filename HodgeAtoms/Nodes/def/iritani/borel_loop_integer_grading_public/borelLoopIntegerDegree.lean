module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth

public noncomputable section

namespace HodgeAtoms




/-- The degree-`w` part of `H_T^*(Y; R)[z]`, with `z` of degree two, as an `R`-submodule. -/
def borelLoopIntegerDegree {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (w : ℤ) :
    Submodule R (BorelLoopCohomologyRing Y R) where
  carrier := {p | ∀ n k : ℕ, (k : ℤ) + 2 * (n : ℤ) ≠ w → (p.coeff n) k = 0}
  zero_mem' := fun n k _ => by rw [Polynomial.coeff_zero]; rfl
  add_mem' := fun {p q} hp hq n k h => by
    rw [Polynomial.coeff_add, DirectSum.add_apply, hp n k h, hq n k h, add_zero]
  smul_mem' := fun c p hp n k h => by
    change (c • p.coeff n) k = 0
    rw [DirectSum.smul_apply, hp n k h, smul_zero]



end HodgeAtoms
