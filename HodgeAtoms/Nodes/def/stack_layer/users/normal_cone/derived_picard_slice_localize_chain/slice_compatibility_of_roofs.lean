module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_localize_chain.picard_localized_chain_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data_public.sliceRestrictionCompatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data_public.sliceRestrictionCompatibility.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsNaturalRestriction.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_localization

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Transport slice compatibility across localization, given a factorization and
right roofs. The same comparisons witness compatibility after localization. -/
@[blueprint "slice_compatibility_of_roofs"]
theorem sliceRestrictionCompatibility_of_roofs {C : Type*} [Category* C] {U V : C} (f : V ⟶ U)
    {X XU XV DU DV : Type*} [Category* X] [Category* XU] [Category* XV]
    [Category* DU] [Category* DV] (RU : X ⥤ XU) (RV : X ⥤ XV)
    (QU : XU ⥤ DU) (QV : XV ⥤ DV)
    (H : X → PicardStackDiagram Cᵒᵖ)
    (HU : XU → PicardStackDiagram (Over U)ᵒᵖ)
    (HV : XV → PicardStackDiagram (Over V)ᵒᵖ)
    (h : ∀ K, (H K).Transition) (hU : ∀ L, (HU L).Transition) (hV : ∀ L, (HV L).Transition)
    (FU : PicardStackDiagram.LocalizedMaps HU hU QU.obj)
    (FV : PicardStackDiagram.LocalizedMaps HV hV QV.obj)
    (chainU : PicardStackDiagram.LocalizedMaps HU hU id)
    (chainV : PicardStackDiagram.LocalizedMaps HV hV id)
    (first : ∀ K, ((H K).reindex (Over.forget U).op).Hom (HU (RU.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (h K)) (hU (RU.obj K)))
    (direct : ∀ K, ((H K).reindex (Over.forget V).op).Hom (HV (RV.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget V).op (h K)) (hV (RV.obj K)))
    (R : XU ⥤ XV) (RD : DU ⥤ DV) (fac : QU ⋙ RD ≅ R ⋙ QV)
    (hFU : PicardStackDiagram.IsLocalizedAssignment HU hU QU (@FU) (@chainU))
    (hFV : PicardStackDiagram.IsLocalizedAssignment HV hV QV (@FV) (@chainV))
    (hRoof : ∀ {K L} (g : QU.obj K ⟶ QU.obj L),
      ∃ (P : XU) (s : P ⟶ K) (t : P ⟶ L), IsIso (QU.map s) ∧ QU.map s ≫ g = QU.map t)
    (hChain : sliceRestrictionCompatibility f RU RV (𝟭 _) (𝟭 _) H HU HV h hU hV
      (@chainU) (@chainV) first direct (@chainV) R) :
    sliceRestrictionCompatibility f RU RV QU QV H HU HV h hU hV
      (@FU) (@FV) first direct (@chainV) R := by
  rw [sliceRestrictionCompatibility_def] at hChain ⊢
  obtain ⟨RC, chainFactors, complexCompare, η, hNatural, hComposite⟩ := hChain
  rw [PicardStackDiagram.isNaturalRestriction_def] at hNatural
  refine ⟨RD, fac, complexCompare, η, ?_, hComposite⟩
  refine PicardStackDiagram.isNaturalRestriction_of_roofs _ R RD fac
    (@FU) (@FV) (@chainU) (@chainV) hFU hFV η hNatural.1 ?_ (@hRoof)
  intro K L g
  have hn := chainFactors.hom.naturality g
  simp only [Functor.comp_map, Functor.id_map] at hn
  have hConj : chainFactors.inv.app K ≫ RC.map g ≫ chainFactors.hom.app L = R.map g := by
    simp only [hn, Iso.inv_hom_id_app_assoc]
  refine PicardStackDiagram.localizedChainSquare _ R QU QV (@FU) (@FV) (@chainU) (@chainV)
    η g (hFU.1 g) (hFV.1 (R.map g)) ?_
  have hs := @hNatural.2 K L g
  dsimp only [Functor.id_map] at hs
  simpa only [hConj] using hs

end HodgeAtoms.Stack
