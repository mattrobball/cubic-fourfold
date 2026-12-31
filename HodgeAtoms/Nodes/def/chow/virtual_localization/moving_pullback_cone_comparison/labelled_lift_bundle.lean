module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding_chern
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_labels
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_component
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_descent_bounded
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.descending_lift

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
/-- The product of the group with the stack. -/
local notation "Prod[" T ", " F "]" => StackOver.X (groupSchemeActionProduct (Grp.X T) (OnBase F))
/-- The projection of the product of the group with the stack. -/
local notation "pr[" T ", " F "]" =>
  groupSchemeActionProjectionPseudofunctor (Grp.X T) (OnBase F)
/-- The quotient by the trivial action. -/
local notation "Quot[" G ", " F "]" =>
  StackOver.X (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) (F).val))
/-- The atlas of the quotient by the trivial action. -/
local notation "atlas[" G ", " F "]" => CommaMorphism.left
  (stackActionQuotientAtlasMap G F (trivialCoherentAction (yonedaGrp.obj G) (F).val))

/-- A lift of a linearization to the flat site descends along the labelled atlas. -/
theorem exists_bundle_of_labelled_lift {S : Scheme.{u}} [CompactSpace S] (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
    (w : StackActionQuotientLabelledCellWitness G F T e pr[T, F]
      (trivialDmStackGroupAction T F).smul rfl rfl)
    (hF : IsDeligneMumford (OnBase F).X) (hP : IsDeligneMumford Prod[T, F])
    (hT : IsDeligneMumford (tripDom (S := S) (G := T.X) (OnBase F).toBase))
    (hFft : dmFiniteTypeProperStacks.IsFiniteTypeStack (OnBase F))
    (cover : ∀ x : (Quot[G, F]).toSchPseudofunctor.CoGrothendieck,
      ∃ (y : (OnBase F).X.toSchPseudofunctor.CoGrothendieck)
        (f : (Pseudofunctor.CoGrothendieck.map atlas[G, F]).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (M : DifferentialStackModules (OnBase F).X)
    (L : DmStackModuleLinearization S T.X hF (trivialDmStackGroupAction T F) hP hT M) 
    (lin : (dmModulePullback (Y := Prod[T, F]) (Z := (OnBase F).X) pr[T, F] hF hP).obj M ≅ (dmModulePullback (Y := Prod[T, F]) (Z := (OnBase F).X) pr[T, F] hF hP).obj M)
    (cell : (pr[T, F] ≫ atlas[G, F] :
      (Prod[T, F]).toSchPseudofunctor ⟶ (Quot[G, F]).toSchPseudofunctor) ≅ pr[T, F] ≫ atlas[G, F])
    (cart : IsTwoCartesianWithCell (F := (OnBase F).X) (X := Quot[G, F]) (F' := Prod[T, F])
      (X' := (OnBase F).X) atlas[G, F] atlas[G, F] pr[T, F] pr[T, F] cell)
    (hlin : HEq lin L.lin) (hcell : HEq cell w.cell)
    (E : StackFiniteLocallyFreeModule (OnBase F).X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ M)
    (c : (stackFiniteLocallyFree_pullback (Z := Prod[T, F]) (Y := (OnBase F).X) pr[T, F] E).carrier ⟶
      (stackFiniteLocallyFree_pullback (Z := Prod[T, F]) (Y := (OnBase F).X) pr[T, F] E).carrier)
    (hl : IsLinearizationLift (P := Prod[T, F]) (F := (OnBase F).X) pr[T, F] hF hP E M ε lin c) :
    ∃ (B : StackFiniteLocallyFreeModule Quot[G, F])
      (e' : E.carrier ≅ (stackFiniteLocallyFree_pullback (Z := (OnBase F).X) (Y := Quot[G, F]) atlas[G, F] B).carrier),
      stackFiniteLocallyFree_pullbackMap (W := Prod[T, F]) (Z := (OnBase F).X) pr[T, F] e'.hom ≫
        stackModuleCellMap (W := Prod[T, F]) (F := (OnBase F).X) (Z := (OnBase F).X)
          (X := Quot[G, F]) pr[T, F] atlas[G, F] pr[T, F] atlas[G, F] cell B =
      c ≫ stackFiniteLocallyFree_pullbackMap (W := Prod[T, F]) (Z := (OnBase F).X) pr[T, F] e'.hom := by
    obtain ⟨n, hn⟩ := stackFiniteLocallyFree_rank_bounded_of_finiteType (OnBase F) hFft E
    exact exists_bundle_of_label_laws T.X (OnBase F) (Q := Quot[G, F]) atlas[G, F]
      cover E n hn cell c cart
      (fun x => by
        obtain ⟨g, hg⟩ := exists_label_of_groupPoint F T x 1
        exact ⟨g, labelledCell_component_one G F T e w cell hcell x g hg,
          carrierLinearization_one F T hF hP hT E M ε L lin hlin c hl x g hg⟩)
      (fun x g h => by
        obtain ⟨l, hgl⟩ := exists_label_of_groupPoint F T x
          (sliceExtensionActionGroupPoint F.property.1 F.property.2 x.base ⟨h.1, x.fiber, h.2⟩ *
            sliceExtensionActionGroupPoint F.property.1 F.property.2 x.base ⟨g.1, x.fiber, g.2⟩)
        exact ⟨l, labelComponent_mul_of_fibre T.X (OnBase F) (Q := Quot[G, F]) atlas[G, F] cell x g h l
            (labelledCell_fibre_mul G F T e w cell hcell x.base x.fiber g h l hgl),
          carrierLinearization_mul F T hF hP hT E M ε L lin hlin c hl x h g l
            hgl⟩)

end HodgeAtoms
