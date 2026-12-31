module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.slice_lift

/-!
# Fixed objects give points of the fixed stack
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- An object of the ambient stack of a fixed component which is isomorphic to the value of an object
fixed by a torus covering the acting torus is the value of an object of the fixed stack. -/
theorem EquivariantFixedComponentData.exists_fixedStack_point_of_essImage {k : Type} [Field k]
    {r : ℕ} (D : EquivariantFixedComponentData k r) (i : TorusReparametrizations D.torus.val)
    (T : Over (Spec (CommRingCat.of k))) (y : D.space.stack.val.obj ⟨op T⟩)
    (hy : (HomotopyFixedFiber.evaluateToFiber i.overTarget D.space.action T).essImage y) :
    letI := (torusReparametrizations_isFiltered D.torus.property).1
    ∃ z : D.fixedStackPresentation.stackOver.X.toSchPseudofunctor.obj ⟨op T.left⟩,
      Nonempty ((D.fixedStackPresentation.toOriginalOver.left.app ⟨op T.left⟩).toFunctor.obj z ≅
        SliceExtension.mk (F := D.space.stack.val) T.hom y) := by
  letI : IsFiltered (TorusReparametrizations D.torus.val) :=
    (torusReparametrizations_isFiltered D.torus.property).1
  rw [← D.fixedStackPresentation.stages.forget_essImage i T] at hy
  obtain ⟨yStage, ⟨eStage⟩⟩ := hy
  let yCol := ((D.fixedStackPresentation.colimit.cocone.leg i).hom.app
    ⟨op T⟩).toFunctor.obj yStage
  let z : D.fixedStackPresentation.stackOver.X.toSchPseudofunctor.obj ⟨op T.left⟩ :=
    SliceExtension.mk (F := D.fixedStackPresentation.colimit.stackification.stack.val) T.hom yCol
  refine ⟨z, ?_⟩
  obtain ⟨isoEv⟩ := D.fixedStackPresentation.toOriginalOver_iso
  obtain ⟨eEv, heEv⟩ := Stack.StackOver.ofSliceMap_comparison
    D.fixedStackPresentation.colimit.stackification.stack.property.1
    D.space.stack.property.1
    D.fixedStackPresentation.colimit.stackification.stack.property.2
    D.space.stack.property.2
    D.fixedStackPresentation.toOriginal.hom
  have isoEvPt : ((D.fixedStackPresentation.toOriginalOver.left.app ⟨op T.left⟩).toFunctor.obj z) ≅
      (inclFibre (F := D.space.stack.val) T.left T.hom).obj
        ((D.fixedStackPresentation.toOriginal.hom.app
          ⟨op T⟩).toFunctor.obj yCol) := by
    refine ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp isoEv
      ⟨op T.left⟩)).app _).symm ≪≫ ?_
    exact (Stack.nonempty_inclFibre_iso_of_comparison _ _ _ _
      D.fixedStackPresentation.toOriginal.hom
      (Stack.StackOver.ofSliceMap _ _ _ _
        D.fixedStackPresentation.toOriginal.hom) eEv heEv T.left T.hom yCol).some
  obtain ⟨ecomp, _⟩ := D.fixedStackPresentation.compatible
  let isoMap := (stackUnderlying (Scheme.fppfTopology.over
    (Spec (CommRingCat.of k)))).toPrelaxFunctor.map₂Iso (ecomp i)
  have isoForget0 : ((D.fixedStackPresentation.stages.forget.leg
        i).hom.app ⟨op T⟩).toFunctor.obj yStage ≅
      (D.fixedStackPresentation.toOriginal.hom.app
        ⟨op T⟩).toFunctor.obj
        (((D.fixedStackPresentation.colimit.cocone.leg i).hom.app
          ⟨op T⟩).toFunctor.obj yStage) :=
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp isoMap
      ⟨op T⟩)).app yStage).symm
  exact ⟨isoEvPt ≪≫
    (inclFibre (F := D.space.stack.val) T.left T.hom).mapIso (isoForget0.symm ≪≫ eStage)⟩

end HodgeAtoms
