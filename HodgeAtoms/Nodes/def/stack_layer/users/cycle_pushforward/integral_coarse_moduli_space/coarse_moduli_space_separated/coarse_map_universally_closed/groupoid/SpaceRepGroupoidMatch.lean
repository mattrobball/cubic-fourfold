module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The groupoid structure `G` on the representing scheme `V` is the canonical one
from the representation `rep` of the self 2-fibre product of `a : h_U ⟶ Y`: under the
identification `ε`, the unit arrow at `m` goes to the identity-isomorphism section, an
arrow goes to the section of its inverse isomorphism, and a composite arrow goes to
the section of the composite isomorphism. -/
@[blueprint "space_rep_groupoid_match"]
structure SpaceRepGroupoidMatch {Y : StackInGroupoids.{u}} {U V : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack U) Y} (rep : SpaceRep a a)
    (ε : yoneda.obj V ≅ rep.space) (G : AffineSchemeGroupoid U V) : Prop where
  unit_match : ∀ {T : Scheme.{u}} (m : T ⟶ U),
    ε.hom.app (Opposite.op T) (m ≫ G.unit) =
      rep.pointOf ⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, Iso.refl _⟩
  inverse_match : ∀ {T : Scheme.{u}} (g : T ⟶ V),
    ε.hom.app (Opposite.op T) (g ≫ G.inverse) =
      rep.pointOf ⟨(rep.objOf (ε.hom.app (Opposite.op T) g)).snd,
        (rep.objOf (ε.hom.app (Opposite.op T) g)).fst,
        (rep.objOf (ε.hom.app (Opposite.op T) g)).iso.symm⟩
  composition_match : ∀ {T : Scheme.{u}} (p q : T ⟶ V)
      (h : p ≫ G.target = q ≫ G.source)
      (hmid : (rep.objOf (ε.hom.app (Opposite.op T) p)).snd =
        (rep.objOf (ε.hom.app (Opposite.op T) q)).fst),
    ε.hom.app (Opposite.op T) (pullback.lift p q h ≫ G.composition) =
      rep.pointOf ⟨(rep.objOf (ε.hom.app (Opposite.op T) p)).fst,
        (rep.objOf (ε.hom.app (Opposite.op T) q)).snd,
        (rep.objOf (ε.hom.app (Opposite.op T) p)).iso ≪≫
          eqToIso (congrArg (a.app ⟨Opposite.op T⟩).toFunctor.obj hmid) ≪≫
          (rep.objOf (ε.hom.app (Opposite.op T) q)).iso⟩

end HodgeAtoms.Stack
