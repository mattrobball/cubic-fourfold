module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas.api

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace RelativeDmCotangentPresentation

variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}

/-- The target atlas of the presentation built from a smooth atlas is the chosen atlas. -/
theorem ofSmoothAtlas_base (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor) :
    (ofSmoothAtlas (f := f) hX hS a).base = a :=
  ofEtaleAtlas_base hS a _ _ _

end RelativeDmCotangentPresentation
end HodgeAtoms.Stack
