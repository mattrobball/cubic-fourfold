module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data_public.sliceRestrictionCompatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data_public.sliceRestrictionCompatibility.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsNaturalRestriction.api

public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

/-- Transport of slice restriction compatibility along equalities of the
three families of (diagram, transition) pairs and pointwise heterogeneous
equalities of the localized maps, the first comparison, the direct
comparison, and the chain assignment. -/
theorem sliceRestrictionCompatibility_transport {C : Type u} [Category.{v} C] {U V : C}
    (f : V ⟶ U)
    {X XU XV DU DV : Type*} [Category* X] [Category* XU] [Category* XV]
    [Category* DU] [Category* DV]
    (RU : X ⥤ XU) (RV : X ⥤ XV)
    (QU : XU ⥤ DU) (QV : XV ⥤ DV)
    (H : X → PicardStackDiagram Cᵒᵖ)
    (HU : XU → PicardStackDiagram (Over U)ᵒᵖ)
    (HV : XV → PicardStackDiagram (Over V)ᵒᵖ)
    (h : ∀ K, (H K).Transition) (hU : ∀ L, (HU L).Transition) (hV : ∀ L, (HV L).Transition)
    (H' : X → PicardStackDiagram Cᵒᵖ)
    (HU' : XU → PicardStackDiagram (Over U)ᵒᵖ)
    (HV' : XV → PicardStackDiagram (Over V)ᵒᵖ)
    (h' : ∀ K, (H' K).Transition) (hU' : ∀ L, (HU' L).Transition)
    (hV' : ∀ L, (HV' L).Transition)
    (FU : PicardStackDiagram.LocalizedMaps HU hU QU.obj)
    (FV : PicardStackDiagram.LocalizedMaps HV hV QV.obj)
    (FU' : PicardStackDiagram.LocalizedMaps HU' hU' QU.obj)
    (FV' : PicardStackDiagram.LocalizedMaps HV' hV' QV.obj)
    (first : ∀ K, ((H K).reindex (Over.forget U).op).Hom (HU (RU.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (h K)) (hU (RU.obj K)))
    (direct : ∀ K, ((H K).reindex (Over.forget V).op).Hom (HV (RV.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget V).op (h K)) (hV (RV.obj K)))
    (first' : ∀ K, ((H' K).reindex (Over.forget U).op).Hom (HU' (RU.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (h' K)) (hU' (RU.obj K)))
    (direct' : ∀ K, ((H' K).reindex (Over.forget V).op).Hom (HV' (RV.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget V).op (h' K)) (hV' (RV.obj K)))
    (chain : PicardStackDiagram.LocalizedMaps HV hV id)
    (chain' : PicardStackDiagram.LocalizedMaps HV' hV' id)
    (R : XU ⥤ XV)
    (hDiag : ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) = ⟨H' K, h' K⟩)
    (hDiagU : ∀ K, (⟨HU K, hU K⟩ : Σ P, P.Transition) = ⟨HU' K, hU' K⟩)
    (hDiagV : ∀ K, (⟨HV K, hV K⟩ : Σ P, P.Transition) = ⟨HV' K, hV' K⟩)
    (hFU : ∀ {K L : XU} (g : QU.obj K ⟶ QU.obj L), HEq (FU g) (FU' g))
    (hFV : ∀ {K L : XV} (g : QV.obj K ⟶ QV.obj L), HEq (FV g) (FV' g))
    (hfirst : ∀ K, HEq (first K) (first' K))
    (hdirect : ∀ K, HEq (direct K) (direct' K))
    (hchain : ∀ {K L : XV} (g : K ⟶ L), HEq (chain g) (chain' g)) :
    sliceRestrictionCompatibility f RU RV QU QV H HU HV h hU hV FU FV first direct chain R ↔
      sliceRestrictionCompatibility f RU RV QU QV H' HU' HV' h' hU' hV' FU' FV' first' direct'
        chain' R := by
  obtain rfl : H = H' := funext fun K => congrArg Sigma.fst (hDiag K)
  obtain rfl : HU = HU' := funext fun K => congrArg Sigma.fst (hDiagU K)
  obtain rfl : HV = HV' := funext fun K => congrArg Sigma.fst (hDiagV K)
  obtain rfl : h = h' := funext fun K => eq_of_heq (Sigma.mk.inj (hDiag K)).2
  obtain rfl : hU = hU' := funext fun K => eq_of_heq (Sigma.mk.inj (hDiagU K)).2
  obtain rfl : hV = hV' := funext fun K => eq_of_heq (Sigma.mk.inj (hDiagV K)).2
  have hFUeq : ∀ {K L : XU} (g : QU.obj K ⟶ QU.obj L), FU g = FU' g := by
    intro K L g
    exact eq_of_heq (hFU g)
  have hFVeq : ∀ {K L : XV} (g : QV.obj K ⟶ QV.obj L), FV g = FV' g := by
    intro K L g
    exact eq_of_heq (hFV g)
  have hfirsteq : ∀ K, first K = first' K := by
    intro K
    exact eq_of_heq (hfirst K)
  have hdirecteq : ∀ K, direct K = direct' K := by
    intro K
    exact eq_of_heq (hdirect K)
  have hchaineq : ∀ {K L : XV} (g : K ⟶ L), chain g = chain' g := by
    intro K L g
    exact eq_of_heq (hchain g)
  simp only [sliceRestrictionCompatibility_def, PicardStackDiagram.isNaturalRestriction_def,
    hFUeq, hFVeq, hfirsteq, hdirecteq, hchaineq]

end HodgeAtoms.Stack
