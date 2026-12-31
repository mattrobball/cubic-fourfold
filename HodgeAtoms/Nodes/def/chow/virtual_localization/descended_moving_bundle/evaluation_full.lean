module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}

/-- Fullness of the extended map on scheme fibres implies fullness on each slice summand. -/
theorem sliceMap_full_of_closedImmersion {F : FppfSliceStack S} (a : F.val ⟶ X.val)
    (ha : Stack.IsClosedImmersion
      (StackOver.ofSliceMap F.property.1 X.property.1 F.property.2 X.property.2 a).left)
    (U : Over S) : (a.app ⟨op U⟩).toFunctor.Full := by
  have hm := (isClosedImmersion_fibrewise_fullyFaithful _ ha U.left).2
  rw [StackOver.ofSliceMap_left] at hm
  have hc : ((a.app ⟨op U⟩).toFunctor ⋙ (inclFibre (F := X.val) U.left U.hom)).Full := by
    have hf : ((inclFibre (F := F.val) U.left U.hom) ⋙
        ((sliceExtensionMap a).app ⟨op U.left⟩).toFunctor).Full := inferInstance
    rw [sliceMap_inclFibre_eq] at hf
    exact hf
  exact @CategoryTheory.Functor.Full.of_comp_faithful _ _ _ _ _ _
    (a.app ⟨op U⟩).toFunctor (inclFibre (F := X.val) U.left U.hom) hc
    (inclFibre_faithful (F := X.val) U.left U.hom)

/-- For a closed fixed stage, any arrow of underlying objects lifts to a morphism of
homotopy fixed objects. -/
theorem TorusFixedDiagram.evaluateToFiber_full (D : TorusFixedDiagram X A)
    (s : TorusReparametrizations T) (h : Stack.IsClosedImmersion (D.stageToOriginalOver s).left)
    (U : Over S) : (HomotopyFixedFiber.evaluateToFiber s.overTarget A U).Full := by
  rw [TorusFixedDiagram.stageToOriginalOver_eq] at h
  have hfull : ((D.forget.leg s).hom.app ⟨op U⟩).toFunctor.Full :=
    sliceMap_full_of_closedImmersion (F := D.diagram.obj ⟨s⟩) (X := X)
      ((D.forget.leg s).hom) h U
  let : (HomotopyFixedFiber.evaluate s.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  let : LocallySmall.{u} (HomotopyFixedFiber s.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  let E := ShrinkHoms.equivalence (HomotopyFixedFiber s.overTarget A U)
  let K := (eqToHom (D.fiber_eq s U).symm).toFunctor
  have hk : K.Full := by
    have aux : ∀ {C D : Cat.{u, u+1}} (p : C = D), (eqToHom p).toFunctor.Full := by
      intro C D p
      subst D
      change (𝟭 C).Full
      infer_instance
    exact aux _
  have he : K ⋙ ((D.forget.leg s).hom.app ⟨op U⟩).toFunctor =
      E.inverse ⋙ HomotopyFixedFiber.evaluateToFiber s.overTarget A U := by
    apply actionFiberInclusion_cancel A U
    rw [CategoryTheory.Functor.assoc, CategoryTheory.Functor.assoc,
      HomotopyFixedFiber.evaluateToFiber_spec]
    exact D.evaluate s U
  have hf : (E.inverse ⋙ HomotopyFixedFiber.evaluateToFiber s.overTarget A U).Full := by
    rw [← he]
    infer_instance
  apply CategoryTheory.Functor.full_of_comp_essSurj _ E.inverse
  intro x y φ
  obtain ⟨u, hu⟩ := (E.inverse ⋙ HomotopyFixedFiber.evaluateToFiber s.overTarget A U).map_surjective φ
  exact ⟨E.inverse.map u, hu⟩

end HodgeAtoms
