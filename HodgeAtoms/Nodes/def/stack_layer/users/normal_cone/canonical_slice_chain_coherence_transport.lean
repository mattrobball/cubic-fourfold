module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data_public.sliceRestrictionCompatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_restriction_compatibility_transport

public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false in
/-- Transport of slice restriction compatibility from the primed diagrams with identity localizations,
over variable diagram comparisons and their agreement witnesses: the
reverse direction of `sliceRestrictionCompatibility_transport`. -/
theorem transportPrimed
    {C : Type u} [Category.{v} C] {U V : C} (f : V ⟶ U)
    {X XU XV : Type*} [Category* X] [Category* XU] [Category* XV]
    (RU : X ⥤ XU) (RV : X ⥤ XV)
    {H : X → PicardStackDiagram Cᵒᵖ}
    {HU : XU → PicardStackDiagram (Over U)ᵒᵖ}
    {HV : XV → PicardStackDiagram (Over V)ᵒᵖ}
    {h : ∀ K, (H K).Transition}
    {hU : ∀ L, (HU L).Transition}
    {hV : ∀ L, (HV L).Transition}
    {H' : X → PicardStackDiagram Cᵒᵖ}
    {HU' : XU → PicardStackDiagram (Over U)ᵒᵖ}
    {HV' : XV → PicardStackDiagram (Over V)ᵒᵖ}
    {h' : ∀ K, (H' K).Transition}
    {hU' : ∀ L, (HU' L).Transition}
    {hV' : ∀ L, (HV' L).Transition}
    {FU : PicardStackDiagram.LocalizedMaps HU hU id}
    {FV : PicardStackDiagram.LocalizedMaps HV hV id}
    {FU' : PicardStackDiagram.LocalizedMaps HU' hU' id}
    {FV' : PicardStackDiagram.LocalizedMaps HV' hV' id}
    {first : ∀ K, ((H K).reindex (Over.forget U).op).Hom (HU (RU.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (h K)) (hU (RU.obj K))}
    {direct : ∀ K, ((H K).reindex (Over.forget V).op).Hom (HV (RV.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget V).op (h K)) (hV (RV.obj K))}
    {first' : ∀ K, ((H' K).reindex (Over.forget U).op).Hom (HU' (RU.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (h' K)) (hU' (RU.obj K))}
    {direct' : ∀ K, ((H' K).reindex (Over.forget V).op).Hom (HV' (RV.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget V).op (h' K)) (hV' (RV.obj K))}
    (R : XU ⥤ XV)
    (hprimed : sliceRestrictionCompatibility f RU RV (𝟭 _) (𝟭 _) H' HU' HV' h' hU' hV' (@FU') (@FV') first' direct'
      (@FV') R)
    (hDiag : ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) = ⟨H' K, h' K⟩)
    (hDiagU : ∀ K, (⟨HU K, hU K⟩ : Σ P, P.Transition) = ⟨HU' K, hU' K⟩)
    (hDiagV : ∀ K, (⟨HV K, hV K⟩ : Σ P, P.Transition) = ⟨HV' K, hV' K⟩)
    (hFU : ∀ {K L : XU} (g : K ⟶ L), HEq (FU g) (FU' g))
    (hFV : ∀ {K L : XV} (g : K ⟶ L), HEq (FV g) (FV' g))
    (hfirst : ∀ K, HEq (first K) (first' K))
    (hdirect : ∀ K, HEq (direct K) (direct' K)) :
    sliceRestrictionCompatibility f RU RV (𝟭 _) (𝟭 _) H HU HV h hU hV (@FU) (@FV) first direct (@FV) R :=
  (sliceRestrictionCompatibility_transport f RU RV (𝟭 _) (𝟭 _) H HU HV h hU hV H' HU' HV' h' hU' hV'
    FU FV FU' FV' first direct first' direct' (@FV) (@FV') R
    hDiag hDiagU hDiagV hFU hFV hfirst hdirect hFV).mpr hprimed

end HodgeAtoms.Stack
