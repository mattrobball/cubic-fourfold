module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u



namespace RelativeDmCotangentPresentation

variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}


/-- Extend a chosen target atlas to a compatible presentation using an étale atlas of the
Deligne–Mumford source. -/
def ofSmoothAtlas (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor) : RelativeDmCotangentPresentation f :=
  let H := hX.exists_etale_atlas
  ofEtaleAtlas hS a H.choose_spec.choose H.choose_spec.choose_spec.1
    H.choose_spec.choose_spec.2

end RelativeDmCotangentPresentation
end HodgeAtoms.Stack
