module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projection_kernel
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
    [LocallyOfFinitePresentation H.X.hom] (X Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "A" => trivialCoherentAction (yonedaGrp.obj H) X.val
local notation "P" => stackActionQuotientSlicePresentation H X A
local notation "Q" => stackActionQuotientSlicePresentation H Y (B.restrictGroup (yonedaGrp.map (𝟙 H)))
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "R" => B.restrictGroup (yonedaGrp.map (𝟙 H))

set_option backward.isDefEq.respectTransparency false in
/-- After removing identity restriction, if the quotient bundle descends to the fixed stack, its scalar
comparison with a represented bundle forces the labelled action to
be trivial on sections of that bundle. -/
theorem bigJFixed_restricted_descent (α : (A).action ⟶ (R).action)
    {desc : _} (hp : IsTorsorQuotientCoconeEvaluation (𝟙 H) X X A (𝟙 _) desc)
    (Z : StackInGroupoids.{0}) (hZ : (∀ U : (Over S)ᵒᵖ,
      IsGroupoid (((D).comp Z.toSchPseudofunctor).obj ⟨U⟩)) ∧
      ((D).comp Z.toSchPseudofunctor).IsStack (Scheme.fppfTopology.over S))
    (c : B.action ⟶ (π).comp ((D).comp Z.toSchPseudofunctor))
    (d : (Q).1 ⟶ (D).comp Z.toSchPseudofunctor)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 H) Y ⟨_,hZ⟩ B c d)
    {k : (Q).1 ⟶ (D).comp (sliceExtension (Q).1)}
    (hk : IsSliceInclusion.{1,0,0,1} (Q).1 k)
    (b : sliceExtension (Q).1 ⟶ Z.toSchPseudofunctor) (e : k ≫ (D).whiskerLeft b ≅ d)
    (L : StackFiniteLocallyFreeModule Z)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient H Y R).X)
    (hb : ∀ (z : (stackActionQuotient H Y R).X.toSchPseudofunctor.CoGrothendieck)
      (a : z ⟶ z) (ha : a.base = 𝟙 z.base),
      bigJFixed_scalar_action N a ha 1 → ∀ s, L.carrier.val.map ((M b).map a).op s = s)
    (E : StackFiniteLocallyFreeModule (StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (h : (stackFiniteLocallyFree_pullback (Z := (stackActionQuotient H X A).X) (Y := (stackActionQuotient H Y R).X) (stackActionQuotientMap H X Y A R α).left N).carrier ≅
      (stackFiniteLocallyFree_pullback (Z := (stackActionQuotient H X A).X) (Y := (StackOver.ofSlice X.val X.property.1 X.property.2).X) (trivialActionQuotientProjection H X desc hp).left E).carrier)
    : ∃ a : (A).action ⟶ B.action, HEq a α ∧ ∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X),
    ∀ s, L.carrier.val.map (bigJFixed_label_loop U x g (a ≫ c)).op s = s :=
  bigJFixed_identity_action H X Y B α hp Z hZ c d hd hk b e L
    (bigJFixed_projection_kernel H Y R («P» := stackActionQuotient H X A)
    («R» := StackOver.ofSlice X.val X.property.1 X.property.2) (Z := Z)
    (trivialActionQuotientProjection H X desc hp)
    (stackActionQuotientMap H X Y A R α) b L N hb E h)
end
end HodgeAtoms
