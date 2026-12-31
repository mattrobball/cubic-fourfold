module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
variable {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}

/-- If the atlas of a quotient is representable with smooth and with surjective projections,
then the slice extension of the quotient is an algebraic stack: an étale atlas of `X`
composes with the atlas. -/
theorem coherentStackQuotientAtlas_isAlgebraicStack
    (Q : CoherentStackActionQuotient A) (hX : IsDeligneMumford (OnBase X).X)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) (coherentStackQuotientAtlas G Q).left)
    (hps : IsRepresentableWith (HoldsViaSome @Surjective)
      (coherentStackQuotientAtlas G Q).left) :
    IsAlgebraicStack (OnBase Q.stack).X := by
  obtain ⟨U, pU, hpU, hpUs⟩ := hX.exists_etale_atlas
  refine SmoothAtlas.isAlgebraicStack _ ⟨U, ?_, ?_, ?_⟩
  · exact pU.vcomp (coherentStackQuotientAtlas G Q).left
  · exact compositionRepresentableEtaleSmooth pU _ hpU hp
  · exact compositionRepresentableSurjective pU _ hpU hpUs hps

end HodgeAtoms.Stack
