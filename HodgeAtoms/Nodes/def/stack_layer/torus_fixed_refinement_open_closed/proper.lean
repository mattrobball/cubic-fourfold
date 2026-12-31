module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_descent
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.flat_fp
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.open_locus

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Refining a split torus reparametrization gives a proper map of stages. -/
@[blueprint "torus_fixed_refinement_open_closed_proper"]
theorem torusFixedRefinement_proper
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (hLfp :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∃ U : Stack.SmoothAtlas X₀.X.toSchPseudofunctor,
        LocallyOfFinitePresentation (X₀.str
          ((U.map.app ⟨op U.U⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.U ⟶ U.U)) from ⟨⟨𝟙 U.U⟩⟩))))
    (D : TorusFixedDiagram X A) {i j : TorusReparametrizations T} (a : i ⟶ j) :
    let F := D.diagram.obj ⟨i⟩
    let G := D.diagram.obj ⟨j⟩
    let r := Classical.choose (Stack.StackOver.ofSlice_map_exists
      F.property.1 G.property.1 F.property.2 G.property.2
      (D.diagram.map ⟨a⟩).hom)
    Stack.IsRepresentableWith (fun _ _ q =>
      MorphismProperty.presheaf @AlgebraicGeometry.IsProper q) r.left := by
  intro F G r
  refine Stack.isRepresentableWith_isProper_of_fibres r.left fun T₀ t => ?_
  obtain ⟨O, hOclosed, huniq, himg⟩ := torusFixedRefinement_exists_locus X A D a
    (fun {R : Scheme.{u}} (O : R.Opens) => IsClosed (O : Set R))
    (fun W y => torusFixedRefinement_openLocus_isClosed X A hDM hSep a W y) T₀ t
  exact ⟨O, hOclosed, huniq, himg⟩

end HodgeAtoms
