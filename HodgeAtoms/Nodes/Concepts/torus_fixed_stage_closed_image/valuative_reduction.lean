module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.FractionRing
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.atlas_closed
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.slice_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- The valuative test for the essential image of fixed objects suffices for
closedness of the stage on arbitrary represented scheme tests. -/
theorem TorusFixedDiagram.closedImage_of_valuative
    {S : Scheme.{u}} [IsLocallyNoetherian S] {T : Grp (Over S)}
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (D : TorusFixedDiagram X A) (i : TorusReparametrizations T)
    (hLft : Stack.dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (hi : Stack.IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @AlgebraicGeometry.IsImmersion q)
      (D.stageToOriginalOver i).left)
    (extend : ∀ (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
        (b : Spec (.of R) ⟶ S) (x : X.val.obj ⟨op (Over.mk b)⟩),
      let j := Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
      let q : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (j ≫ b))).essImage
        ((X.val.map q.op.toLoc).toFunctor.obj x) →
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk b)).essImage x)
    {U : Scheme.{u}} {x : StackInGroupoids.Hom (Stack.schemeStack U)
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X}
    (P : Stack.SpaceRep (D.stageToOriginalOver i).left x)
    (hImm : MorphismProperty.presheaf @AlgebraicGeometry.IsImmersion P.toBase) :
    MorphismProperty.presheaf (fun _ _ f => IsClosed (Set.range f)) P.toBase := by
  let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
  obtain ⟨_, B, hB⟩ := (Stack.dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff X₀).mp hLft
  have : IsLocallyNoetherian B.U := LocallyOfFiniteType.isLocallyNoetherian (X₀.atlasStr B)
  obtain ⟨Q, hQ⟩ := ((Stack.isRepresentableWith_iff _).mp hi).2.2 B.U B.map
  obtain ⟨Z, k, r, hp⟩ := hQ.rep (yoneda.map (𝟙 B.U))
  have : IsImmersion k := hQ.property _ r k hp
  have hc : IsClosed (Set.range k) := by
    refine Stack.SpaceRep.isClosed_range_of_valuation (G := X₀.X) Q hp ?_
    intro R _ _ _ a j
    apply D.stage_lift_of_restriction i B.map a j
    intro b y q
    have he := extend R b y
    dsimp only at he
    rw [← D.forget_essImage, ← D.forget_essImage] at he
    exact he
  refine ⟨hImm.rep, ?_⟩
  intro V W g fst f hpb
  obtain ⟨g, rfl⟩ : ∃ g' : V ⟶ U, yoneda.map g' = g :=
    ⟨yoneda.preimage g, yoneda.map_preimage g⟩
  have : IsImmersion f := hImm.property _ fst f hpb
  exact Stack.SpaceRep.isClosed_range_of_atlas (G := X₀.X) B Q hp hc P hpb

end HodgeAtoms
