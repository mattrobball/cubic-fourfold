module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The unit of an affine scheme groupoid is a section of its target map, so the induced map on
global functions is injective. -/
@[blueprint "finite_groupoid_target_appTop_injective"]
theorem finite_groupoid_target_appTop_injective
    {V R : Scheme.{u}} [IsAffine V] [IsAffine R]
    (G : AffineSchemeGroupoid V R) :
    Function.Injective G.target.appTop.hom := by
  have hcomp : G.target.appTop ≫ G.unit.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop G.unit G.target, G.unit_target]
    simp
  have hleft : Function.LeftInverse G.unit.appTop.hom G.target.appTop.hom := by
    intro x
    have h := congrArg (fun f : CommRingCat.Hom _ _ => f.hom x) hcomp
    simpa [CommRingCat.hom_comp] using h
  exact hleft.injective

end HodgeAtoms.Stack
