module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_action
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false

section
variable {S : Scheme.{0}} (H : Grp (Over S)) [IsAffineHom H.X.hom] [Flat H.X.hom]
    [LocallyOfFinitePresentation H.X.hom] (Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
local notation "Q" => stackActionQuotient H Y B
local notation "G" => stackActionQuotientSlicePresentation H Y B

set_option backward.isDefEq.respectTransparency false in
/-- Kernel comparison in the over-category presentation of both maps,
with sections taken on the absolute slice extension. -/
theorem bigJFixed_projection_kernel {P R : StackOver S} {Z : StackInGroupoids.{0}}
    (p : StackOver.Hom P R) (q : StackOver.Hom P Q)
    (b : sliceExtension (G).1 ⟶ Z.toSchPseudofunctor)
    (L : StackFiniteLocallyFreeModule Z) (N : StackFiniteLocallyFreeModule (Q).X)
    (hb : ∀ (z : (Q).X.toSchPseudofunctor.CoGrothendieck)
      (a : z ⟶ z) (ha : a.base = 𝟙 z.base),
      bigJFixed_scalar_action N a ha 1 → ∀ s, L.carrier.val.map ((M b).map a).op s = s)
    (E : StackFiniteLocallyFreeModule R.X)
    (h : (stackFiniteLocallyFree_pullback (Z := P.X) (Y := (Q).X) q.left N).carrier ≅ (stackFiniteLocallyFree_pullback (Z := P.X) (Y := R.X) p.left E).carrier) :
    ∀ (z : P.X.toSchPseudofunctor.CoGrothendieck) (a : z ⟶ z), a.base = 𝟙 z.base →
      (M p.left).map a = 𝟙 _ → ∀ s, L.carrier.val.map ((M b).map ((M q.left).map a)).op s = s :=
  bigJFixed_slice_kernel H Y B (P := P.X) (R := R.X) (Z := Z) p.left q.left b L N hb E h
end
end HodgeAtoms
