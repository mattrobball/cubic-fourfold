module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_properties
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_torsor_identification
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorPullbackFst_isModHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_underlying
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma discreteCat_hom_ext' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (f g : a ⟶ b) : f = g := by
  cases f; cases g; rfl

private def discreteCat_hom_of_eq' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (h : a.down.as = b.down.as) : a ⟶ b :=
  Discrete.eqToHom h

private lemma discreteCat_eq_of_hom' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (f : a ⟶ b) : a.down.as = b.down.as :=
  Discrete.eq_of_hom f

private def discreteCat_iso_of_eq' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (h : a.down.as = b.down.as) : a ≅ b :=
  { hom := discreteCat_hom_of_eq' h
    inv := discreteCat_hom_of_eq' h.symm
    hom_inv_id := discreteCat_hom_ext' _ _
    inv_hom_id := discreteCat_hom_ext' _ _ }

private lemma functor_map_comp_apply {C : Type*} [Category C] (F : C ⥤ Type u)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a) :
    F.map g (F.map f x) = F.map (f ≫ g) x :=
  (ConcreteCategory.congr_hom (F.map_comp f g) x).symm

section UnderlyingOpenImmersion

lemma coherentActionUnderlyingMap_comm_square
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {U V : Over S} [ModObj G.X U] [ModObj G.X V]
    (eps : U ⟶ V) [IsModHom G.X eps]
    (X_U X_V : FppfSliceStack S)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (A_V : CoherentGroupPresheafAction (yonedaGrp.obj G) X_V.val)
    (hXU : X_U.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
    (hXV : X_V.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))
    (hAU : A_U.action = (schemeActionPoints G U ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (hAV : A_V.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (f : A_U.action ⟶ A_V.action)
    (hf : f = eqToHom hAU ≫ schemeActionMapStrongTrans G eps ≫ eqToHom hAV.symm) :
    let hFU_grp : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨W⟩) :=
      fun W => hXU ▸ X_U.property.1 W
    let hFU_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).IsStack (Scheme.fppfTopology.over S) :=
      hXU ▸ X_U.property.2
    let hFV_grp : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨W⟩) :=
      fun W => hXV ▸ X_V.property.1 W
    let hFV_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).IsStack (Scheme.fppfTopology.over S) :=
      hXV ▸ X_V.property.2
    let eU : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom)))
        (StackOver.ofSlice X_U.val X_U.property.1 X_U.property.2) :=
      (ofSlice_eq_of_eq hXU.symm hFU_grp hFU_stack X_U.property.1 X_U.property.2) ▸
        ofAlgSpace_to_ofSlice U hFU_grp hFU_stack
    let eV : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom)))
        (StackOver.ofSlice X_V.val X_V.property.1 X_V.property.2) :=
      (ofSlice_eq_of_eq hXV.symm hFV_grp hFV_stack X_V.property.1 X_V.property.2) ▸
        ofAlgSpace_to_ofSlice V hFV_grp hFV_stack
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X.toSchPseudofunctor)
      (G := (StackOver.ofSlice X_V.val X_V.property.1 X_V.property.2).X.toSchPseudofunctor))
      (eU.left.vcomp (coherentActionUnderlyingMap G X_U A_U X_V A_V f).left)
      ((schemeStackMap eps.left).vcomp eV.left)) := by
  intro hFU_grp hFU_stack hFV_grp hFV_stack eU eV
  exact ofSlice_comm_square_aux U X_U.property.1 X_U.property.2 X_V.property.1 X_V.property.2
    (A_U.restrict ▸ A_V.restrict ▸
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
    (coherentActionUnderlyingMap G X_U A_U X_V A_V f)
    (coherentActionUnderlyingMapComparison G X_U A_U X_V A_V f)
    (coherentActionUnderlyingMapComparison_vertical G X_U A_U X_V A_V f)
    eU ((schemeStackMap eps.left).vcomp eV.left)
    (coherentActionUnderlyingMap_target G eps X_U X_V A_U A_V hXU hXV hAU hAV f hf)


end UnderlyingOpenImmersion

end HodgeAtoms.Stack
