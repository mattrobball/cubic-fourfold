module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.open_immersion_lift
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.slice_full
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.of_slice_map_full
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.flat_fp
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

/-! # Refinements are essentially surjective when points lift -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- A refinement transition is essentially surjective on fibres if every object of its target
lifts at every point of the test scheme after a morphism over `S` reaching that point. -/
theorem torusFixedRefinement_essSurj_of_points
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hLfp :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∃ U : Stack.SmoothAtlas X₀.X.toSchPseudofunctor,
        LocallyOfFinitePresentation (X₀.str
          ((U.map.app ⟨op U.U⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.U ⟶ U.U)) from ⟨⟨𝟙 U.U⟩⟩))))
    (D : TorusFixedDiagram X A) {i j : TorusReparametrizations T} (a : i ⟶ j)
    (h : ∀ (W : Over S) (z : (D.diagram.obj ⟨j⟩).val.obj ⟨op W⟩) (w : W.left),
      ∃ (V : Over S) (q : V ⟶ W), w ∈ Set.range q.left ∧
        ∃ x : (D.diagram.obj ⟨i⟩).val.obj ⟨op V⟩,
          Nonempty (((D.diagram.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.obj x ≅
            ((D.diagram.obj ⟨j⟩).val.map q.op.toLoc).toFunctor.obj z))
    (W : Over S) :
    (((D.diagram.map ⟨a⟩).hom.app ⟨op W⟩).toFunctor).EssSurj := by
  refine ⟨fun z => ?_⟩
  let F := D.diagram.obj ⟨i⟩
  let G := D.diagram.obj ⟨j⟩
  let r := Classical.choose (Stack.StackOver.ofSlice_map_exists
    F.property.1 G.property.1 F.property.2 G.property.2 (D.diagram.map ⟨a⟩).hom)
  obtain ⟨e, he⟩ := Classical.choose_spec (Stack.StackOver.ofSlice_map_exists
    F.property.1 G.property.1 F.property.2 G.property.2 (D.diagram.map ⟨a⟩).hom)
  have hfp : Stack.IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf (fun _ _ f =>
      Flat f ∧ LocallyOfFinitePresentation f) q) r.left :=
    torusFixedRefinement_flatFp X A hDM hQS hLfp D a
  have hopen : Stack.IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf
      (fun _ _ f => IsOpenImmersion f) q) r.left :=
    Stack.isRepresentableWith_openImmersion_of_full
      (fun b => Stack.StackOver.ofSlice_map_full _ _ _ _ _
        (torusFixedRefinement_sliceFull X A D a) r e he b) hfp
  have hfib (L : Scheme.{u}) (g : L ⟶ S) (x : F.val.obj ⟨op (Over.mk g)⟩) :
      Nonempty ((r.left.app ⟨op L⟩).toFunctor.obj ((inclFibre (F := F.val) L g).obj x) ≅
        (inclFibre (F := G.val) L g).obj
          (((D.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) :=
    Stack.nonempty_inclFibre_iso_of_comparison F.property.1 G.property.1 F.property.2
      G.property.2 (D.diagram.map ⟨a⟩).hom r e he L g x
  obtain ⟨x, ⟨β⟩⟩ := Stack.exists_obj_of_openImmersion_of_points hopen W.left
    ((inclFibre (F := G.val) W.left W.hom).obj z) (fun w => by
      obtain ⟨V, q, hw, x, ⟨α⟩⟩ := h W z w
      obtain ⟨c⟩ := hfib V.left V.hom x
      refine ⟨V.left, q.left, hw, (inclFibre (F := F.val) V.left V.hom).obj x, ⟨?_⟩⟩
      refine c ≪≫ (inclFibre (F := G.val) V.left V.hom).mapIso α ≪≫ eqToIso ?_
      exact Stack.pullObj_mk (F := G.val) (w₁ := W.hom) q z)
  obtain ⟨g, x₁, hx⟩ : ∃ (g : W.left ⟶ S) (x₁ : F.val.obj ⟨op (Over.mk g)⟩),
      x = (inclFibre (F := F.val) W.left g).obj x₁ :=
    ⟨_, _, (SliceExtension.mk_eta (F := F.val) x).symm⟩
  subst hx
  obtain ⟨c⟩ := hfib W.left g x₁
  have d : (inclFibre (F := G.val) W.left g).obj
        (((D.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk g)⟩).toFunctor.obj x₁) ≅
      (inclFibre (F := G.val) W.left W.hom).obj z := c.symm ≪≫ β
  obtain rfl : g = W.hom := Stack.eq_of_inclFibre_iso d
  exact ⟨x₁, ⟨(inclFibre (F := G.val) W.left W.hom).preimageIso d⟩⟩

end HodgeAtoms
