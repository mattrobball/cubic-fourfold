module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding_chern
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.labelled_lift_bundle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.quotient_linearization_of_lifts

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

/-- A finite locally free module with a linearization for the trivial action of a commutative group,
read along the projection, descends to a bundle on the quotient. -/
theorem exists_projectionLabelledDescent {S : Scheme.{u}} [CompactSpace S] (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
    (w : StackActionQuotientLabelledCellWitness G F T e pr[T, F]
      (trivialDmStackGroupAction T F).smul rfl rfl)
    (hF : IsDeligneMumford (OnBase F).X) (hP : IsDeligneMumford Prod[T, F])
    (hT : IsDeligneMumford (tripDom (S := S) (G := T.X) (OnBase F).toBase))
    (hFft : dmFiniteTypeProperStacks.IsFiniteTypeStack (OnBase F))
    (b : StackInGroupoids.Hom Prod[T, F] (schemeStack S))
    (hPft : dmFiniteTypeProperStacks.IsFiniteTypeStack (⟨Prod[T, F], b⟩ : StackOver S))
    (cover : ∀ x : (Quot[G, F]).toSchPseudofunctor.CoGrothendieck,
      ∃ (y : (OnBase F).X.toSchPseudofunctor.CoGrothendieck)
        (f : (Pseudofunctor.CoGrothendieck.map atlas[G, F]).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (M : DifferentialStackModules (OnBase F).X)
    (hM : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) M)
    (L : DmStackModuleLinearization S T.X hF (trivialDmStackGroupAction T F) hP hT M)
    (lin : (dmModulePullback (Y := Prod[T, F]) (Z := (OnBase F).X) pr[T, F] hF hP).obj M ≅ (dmModulePullback (Y := Prod[T, F]) (Z := (OnBase F).X) pr[T, F] hF hP).obj M)
    (cell : (pr[T, F] ≫ atlas[G, F] :
      (Prod[T, F]).toSchPseudofunctor ⟶ (Quot[G, F]).toSchPseudofunctor) ≅ pr[T, F] ≫ atlas[G, F])
    (cart : IsTwoCartesianWithCell (F := (OnBase F).X) (X := Quot[G, F]) (F' := Prod[T, F])
      (X' := (OnBase F).X) atlas[G, F] atlas[G, F] pr[T, F] pr[T, F] cell)
    (hlin : HEq lin L.lin) (hcell : HEq cell w.cell) :
    ∃ (B : StackFiniteLocallyFreeModule Quot[G, F])
      (ε : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (Z := (OnBase F).X) (Y := Quot[G, F]) atlas[G, F] B)) ≅ M),
      IsQuotientModuleLinearization (F := (OnBase F).X) (Q := Quot[G, F]) (P := Prod[T, F])
        atlas[G, F] pr[T, F] pr[T, F] hF hP B M ε cell lin :=
  exists_quotientLinearization_of_lifts (F := (OnBase F).X) (Q := Quot[G, F])
    (⟨Prod[T, F], b⟩ : StackOver S) pr[T, F] atlas[G, F] hF hP hPft M hM lin cell cart
    fun E ε c hl => exists_bundle_of_labelled_lift G F T e w hF hP hT hFft cover
      M L lin cell cart hlin hcell E ε c hl

end HodgeAtoms
