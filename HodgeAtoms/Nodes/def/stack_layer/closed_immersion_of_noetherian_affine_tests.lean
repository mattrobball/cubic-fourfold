module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_of_noetherian_affine_tests.stackAtlas_isLocallyNoetherian
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_of_noetherian_affine_tests.closedImmersion_descends_from_smoothAtlas
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_of_noetherian_affine_tests.closedImmersion_atlasBaseChange
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Closed immersion can be tested on Noetherian affine charts of a locally finite type target. -/
@[blueprint "closed_immersion_of_noetherian_affine_tests"]
theorem stackClosedImmersion_of_noetherianAffineTests
    {S : Scheme.{u}} [IsLocallyNoetherian S] {Y : Stack.StackOver S}
    {Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Z Y.X)
    (hY : Stack.dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack Y)
    (h : ∀ (U : Scheme.{u}) [IsAffine U] [IsLocallyNoetherian U]
        (t : StackInGroupoids.Hom (Stack.schemeStack U) Y.X),
        ∃ P : Stack.SpaceRep f t,
          MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion P.toBase) :
    Stack.IsClosedImmersion f := by
  obtain ⟨_, A, hLFT⟩ := hY
  have _ : IsLocallyNoetherian A.U := stackAtlas_isLocallyNoetherian A hLFT
  have hBase := closedImmersion_atlasBaseChange f h A hLFT
  exact closedImmersion_descends_from_smoothAtlas f A hBase

end HodgeAtoms
