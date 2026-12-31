module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing

public noncomputable section

namespace HodgeAtoms

/-- The degree-`w` part of `H_T^*(Y)`, as an `R`-subspace. Here `T = ℂˣ` is the torus of
Iritani's setting; the coefficients are in a commutative ring `R` (complex coefficients in
the parent construction). -/
def borelIntegerDegree {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (w : ℤ) : Submodule R (BorelCohomologyRing Y R) where
  carrier := {x | ∀ k : ℕ, (k : ℤ) ≠ w → x k = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy k h => by
    rw [DirectSum.add_apply, hx k h, hy k h, add_zero]
  smul_mem' := fun c x hx k h => by
    rw [DirectSum.smul_apply, hx k h, smul_zero]






end HodgeAtoms
