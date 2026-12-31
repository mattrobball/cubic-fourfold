module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
/-- The fibrewise image of the matching summand contains every matching
object whose glued image is isomorphic to an object of the fixed component. -/
theorem bigJFixed_ordered_image {Q R F : StackOver S}
    (π : StackOver.Hom Q R) (c : ConnectedComponents (StackPoints R.X))
    (i : StackOver.Hom F R) (hi : IsStackConnectedComponentInclusion i.left c)
    (D : ClosedSubstack Q.X)
    (hD : ∀ (U : Scheme.{0}) (x : Q.X.toSchPseudofunctor.obj ⟨op U⟩),
      D.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
        ConnectedComponents.mk (show StackPoints R.X from stackPointsMap π.left (StackPoints.ofObj x u)) = c)
    {X M : FppfSliceStack S} (E : StackOver.Hom Q (OnBase X))
    (hE : ∀ V, (E.left.app V).toFunctor.IsEquivalence)
    (r : StackOver.Hom R (OnBase M))
    (hr : ∀ V, Nonempty (r.left.app V).toFunctor.FullyFaithful)
    (α : X.val ⟶ M.val)
    (h : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (E.left.vcomp (sliceExtensionMap α)) (π.left.vcomp r.left))) :
    ∀ (U : Scheme.{0}) (z : F.X.toSchPseudofunctor.obj ⟨op U⟩)
      (x : (sliceExtension X.val).obj ⟨op U⟩),
    (((sliceExtensionMap α).app ⟨op U⟩).toFunctor.obj x ⟶
      (r.left.app ⟨op U⟩).toFunctor.obj ((i.left.app ⟨op U⟩).toFunctor.obj z)) →
    ∃ y : (D.toStackOver Q).X.toSchPseudofunctor.obj ⟨op U⟩,
      Nonempty ((((D.inclusionOver Q).left.vcomp E.left).app ⟨op U⟩).toFunctor.obj y ≅ x) := by
  intro U z x f
  let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op U⟩
  let e := (E.left.app V).toFunctor
  let l := (r.left.app V).toFunctor
  let : e.IsEquivalence := hE V
  let y := e.objPreimage x
  let g := e.objObjPreimageIso x
  let : l.Full := (hr V).some.full
  let a := (π.left.app V).toFunctor.obj y
  let b := (i.left.app V).toFunctor.obj z
  let k : l.obj a ⟶ l.obj b := (h.some.inv.as.app V).toNatTrans.app y ≫
    ((sliceExtensionMap α).app V).toFunctor.map g.hom ≫ f
  let t := l.preimage k
  have : IsIso t := IsGroupoid.all_isIso (self := R.X.isGroupoid _) t
  have hy : D.objects.prop ⟨op U⟩ y := by
    refine (hD U y).mpr fun u => ?_
    change stackPointsMap π.left (StackPoints.ofObj y u) ∈
      {p : StackPoints R.X | ConnectedComponents.mk p = c}
    apply (Set.ext_iff.mp (isStackConnectedComponentInclusion_range_eq hi) _).mp
    erw [stackPointsMap_ofObj_eq]
    refine ⟨StackPoints.ofObj z u,?_⟩
    erw [stackPointsMap_ofObj_eq]
    exact ofObj_eq_of_iso (X := R.X) (asIso t).symm u
  exact ⟨⟨y,hy⟩,⟨g⟩⟩
end HodgeAtoms
