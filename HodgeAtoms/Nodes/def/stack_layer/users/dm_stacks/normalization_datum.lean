module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

/-!
# Normalization data of an integral closed substack, with chart normality

New-layer restatement (stacks over a separated Noetherian base scheme `B`, any universe `u`) of the
old `normalizationDatum` (stated there over `Spec ℂ` at universe 0; nothing in it uses the complex
numbers). Morphisms between stacks over `B` are morphisms over `B`; the base is separated and
Noetherian because the function fields are read on the selected coarse spaces, which ask for it.
Normality of a chart scheme is TauCeti's `IsNormalScheme` (every stalk an integrally closed domain).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a stack `X` over a separated Noetherian scheme `B` and an integral closed substack `W` of
`X`, the type of supplied normalization data of `W`: a stack `S` over `B` whose whole closed
substack is integral, a morphism `ν : S ⟶ W` over `B`, every étale scheme chart of `S` normal, `ν`
representable with every base change by a scheme represented by a scheme finite over it, a
representable open immersion `V ⟶ W` over `B` whose point map has dense range and over which the
second projection `S ×_W V ⟶ V` is an equivalence on every fibre, and a ring isomorphism `κ(W) ≃
κ(S)` that is pullback along that projection on the selected dense affine opens. This is supplied
data only. -/
@[blueprint "def.stack_layer.users.dm_stacks.normalization_datum"]
structure normalizationDatum {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) where
  /-- The source stack `S`. -/
  source : StackOver B
  /-- An integral closed substack of `S`; its fields carry the separated, finite-type and
  Deligne–Mumford hypotheses on `S`. -/
  sourceWhole : IntegralClosedSubstack source
  /-- The closed substack is the whole of `S`. -/
  source_is_whole : sourceWhole.W.objects.prop = ⊤
  /-- The normalization morphism `ν : S ⟶ W` over `B`. -/
  nu : StackOver.Hom source (W.W.toStackOver X)
  /-- `S` is a normal Deligne–Mumford stack (every representable étale surjective scheme chart
  is a normal scheme). -/
  normal : IsNormalDMStack source.X.toSchPseudofunctor
  /-- `ν` is representable by schemes finite over the base-change scheme. -/
  finite : IsRepresentableWith
    (fun _ _ q => MorphismProperty.presheaf @IsFinite q)
    nu.left
  /-- The dense open `V`. -/
  birationalOpen : StackOver B
  /-- The open immersion `j : V ⟶ W` over `B`. -/
  birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X)
  /-- `j` is a representable open immersion of separated finite-type Deligne–Mumford stacks. -/
  birationalOpenImmersion : dmStackOpenImmersion (W.W.toStackOver X) birationalOpen
    birationalOpenMap
  /-- The continuous point map induced by `j` has dense range. -/
  birationalDense :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    DenseRange (Classical.choose (points_map_continuous (Y := W.W.toStack) birationalOpenMap.left))
  /-- The second projection `S ×_W V ⟶ V` is a fiberwise equivalence. -/
  birationalProjectionEquivalence :
    StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack nu.left birationalOpenMap.left)
      (Y := birationalOpen.X)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nu.left birationalOpenMap.left)
  /-- The isomorphism `κ(W) ≃ κ(S)` of function fields. -/
  fieldIso : substackFunctionField X W ≃+* substackFunctionField source sourceWhole
  /-- `fieldIso` is pullback along `S ×_W V ⟶ V` on the selected dense affine opens. -/
  fieldIso_pullback : normalizationFieldPullback X W source sourceWhole nu birationalOpen
    birationalOpenMap fieldIso

end HodgeAtoms.Stack.IntegralSubstack
