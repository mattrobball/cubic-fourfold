module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_action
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
/-- A descended quotient bundle acts trivially on sections via the
absolute map on the slice extension over the projection kernel. -/
theorem bigJFixed_slice_kernel {P R Z : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom P R) (q : StackInGroupoids.Hom P (Q).X)
    (b : sliceExtension (G).1 ⟶ Z.toSchPseudofunctor)
    (L : StackFiniteLocallyFreeModule Z) (N : StackFiniteLocallyFreeModule (Q).X)
    (hb : ∀ (z : (Q).X.toSchPseudofunctor.CoGrothendieck)
      (a : z ⟶ z) (ha : a.base = 𝟙 z.base),
      bigJFixed_scalar_action N a ha 1 → ∀ s, L.carrier.val.map ((M b).map a).op s = s)
    (E : StackFiniteLocallyFreeModule R)
    (h : (stackFiniteLocallyFree_pullback q N).carrier ≅ (stackFiniteLocallyFree_pullback p E).carrier) :
    ∀ (z : P.toSchPseudofunctor.CoGrothendieck) (a : z ⟶ z), a.base = 𝟙 z.base →
      (M p).map a = 𝟙 _ → ∀ s, L.carrier.val.map ((M b).map ((M q).map a)).op s = s :=
  bigJFixed_marked_kernel (P := P) («Q» := (Q).X) (R := R) (Z := Z) p q b N L hb
    (fun _ a ha ht => bigJFixed_zero_action p q N E h a ha ht)
end
end HodgeAtoms
