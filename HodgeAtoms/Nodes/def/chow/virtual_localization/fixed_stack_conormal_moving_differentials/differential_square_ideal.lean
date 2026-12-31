module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_scheme_conormal_diff

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The pullback along a closed immersion of the differential of a function in the square of its
ideal is zero. -/
theorem pullbackSections_d_eq_zero_of_mem_sq {R : Type u} [CommRing R] {P U : Scheme.{u}}
    [IsAffine P] [P.Over (Spec (CommRingCat.of R))] (j : U ⟶ P) [IsClosedImmersion j]
    (b : Γ(P, ⊤)) (hb : b ∈ (j.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) :
    j.pullbackSections (P.relativeDifferentials R) ⊤
      ((P.universalDerivation R).d (X := op ⊤) b) = 0 := by
  have hker : ∀ x ∈ j.ker.ideal ⟨⊤, isAffineOpen_top P⟩, (j.app ⊤).hom x = 0 := by
    intro x hx
    have hxker : x ∈ RingHom.ker (j.app ⊤).hom := by
      rw [closedImmersion_ker_app_top j]
      exact hx
    exact RingHom.mem_ker.mp hxker
  rw [pow_two] at hb
  refine Submodule.mul_induction_on hb ?_ ?_
  · intro x hx y hy
    rw [(P.universalDerivation R).d_mul (X := op ⊤) x y, map_add, map_smulₛₗ, map_smulₛₗ,
      hker x hx, hker y hy, zero_smul, zero_smul, add_zero]
  · intro x y hx hy
    rw [map_add ((P.universalDerivation R).d (X := op ⊤)) x y, map_add, hx, hy, add_zero]

end HodgeAtoms
