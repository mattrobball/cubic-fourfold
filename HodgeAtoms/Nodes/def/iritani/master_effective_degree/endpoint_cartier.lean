module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Each endpoint section of the projective line over a scheme `B` is an effective Cartier divisor. -/
theorem scalingActionEndpoint_ker_isEffectiveCartier {B : Scheme.{0}} (i : Fin 2) :
    (scalingActionEndpoint (B := B) i).left.ker.IsEffectiveCartier := by
  have hs : (scalingActionEndpoint (B := B) i).left ≫ ProjectiveSpace.toBase (Fin 2) B = 𝟙 B :=
    Over.w (scalingActionEndpoint (B := B) i)
  haveI : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) B) :=
    projective_space_smooth_relative_dimension 1
  haveI : IsSeparated (ProjectiveSpace.toBase (Fin 2) B) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) B)).1
  haveI : IsClosedImmersion (scalingActionEndpoint (B := B) i).left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hs
  exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id _ hs ⊤ (fun _ _ => Set.mem_univ _)

end HodgeAtoms
