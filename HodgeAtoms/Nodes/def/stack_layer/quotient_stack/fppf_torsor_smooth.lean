module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_self_pullback_smooth
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent

/-!
# Smoothness of an fppf torsor under a smooth group scheme

Stacks Project, tags 04UV and 0497. If `π : E ⟶ T` is an fppf `G`-torsor in `Over S` and
`G ⟶ S` is smooth, then the underlying morphism `π.left : E.left ⟶ T.left` is smooth: its
base change along itself, the second projection of `E ×_T E ⟶ E`, is smooth
(`fppfTorsor_selfPullback_smooth`), and smoothness descends along the surjective, flat,
locally of finite presentation morphism `π.left` itself. No quasi-compactness assumption on
`π` is needed.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- If `π : E ⟶ T` is an fppf `G`-torsor in `Over S` with `G` smooth over `S`, then the
underlying morphism of schemes `π.left` is smooth. -/
@[blueprint "def.stack_layer.quotient_stack.fppf_torsor_smooth"]
theorem fppfTorsor_smooth {G T E : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ T) [IsFppfGTorsor (G := G) π] [Smooth G.hom] :
    Smooth π.left := by
  have : IsZariskiLocalAtTarget (@Smooth : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth) (Q := RingHom.Smooth)
  have : MorphismProperty.DescendsAlong (@Smooth : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
      (@Smooth)
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (f := π.left) (g := π.left) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    (fppfTorsor_selfPullback_smooth (G := G) π)

end HodgeAtoms.Stack
