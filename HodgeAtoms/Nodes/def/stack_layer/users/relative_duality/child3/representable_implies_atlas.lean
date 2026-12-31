module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If a morphism of Deligne–Mumford stacks is representable with smooth and surjective
projections, then it is smooth and surjective in the atlas definition. -/
@[blueprint "def.stack_layer.users.relative_duality.child3.representable_implies_atlas"]
theorem smoothSurjectiveDMStackHom_representable_implies_atlas
    {X' X : StackInGroupoids.{u}}
    (hX' : IsDeligneMumford X') (hX : IsDeligneMumford X)
    (g : StackInGroupoids.Hom X' X)
    (hrep : IsRepresentableWith (fun _ _ _ => True) g)
    (hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) g)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) g) :
    SmoothSurjectiveDMStackHom hX' hX g := by
  obtain ⟨U, p, hE, hS⟩ := hX'.exists_etale_atlas
  exact (smoothSurjectiveDMStackHom_iff hX' hX g).mpr ⟨U, p, hE, hS,
    compositionRepresentableEtaleSmooth p g hE hsmooth,
    compositionRepresentableSurjective p g hE hS hsurj⟩

end HodgeAtoms.Stack
