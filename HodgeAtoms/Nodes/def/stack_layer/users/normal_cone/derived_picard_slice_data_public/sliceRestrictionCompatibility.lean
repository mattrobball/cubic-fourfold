module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsNaturalRestriction

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

set_option maxHeartbeats 55000



/-- For a fixed arrow `f : V ⟶ U`, the chosen diagram maps are compatible if
there are additive equivalences along `(Over.map f).op` that intertwine the maps
between functor images and identify successive restriction with direct restriction. -/
@[blueprint "HodgeAtoms.Stack.sliceRestrictionCompatibility"]
def sliceRestrictionCompatibility {C : Type u} [Category.{v} C] {U V : C} (f : V ⟶ U)
    {X XU XV DU DV : Type*} [Category* X] [Category* XU] [Category* XV]
    [Category* DU] [Category* DV]
    (RU : X ⥤ XU) (RV : X ⥤ XV)
    (QU : XU ⥤ DU) (QV : XV ⥤ DV)
    (H : X → PicardStackDiagram Cᵒᵖ)
    (HU : XU → PicardStackDiagram (Over U)ᵒᵖ)
    (HV : XV → PicardStackDiagram (Over V)ᵒᵖ)
    (h : ∀ K, (H K).Transition) (hU : ∀ L, (HU L).Transition) (hV : ∀ L, (HV L).Transition)
    (FU : PicardStackDiagram.LocalizedMaps HU hU QU.obj)
    (FV : PicardStackDiagram.LocalizedMaps HV hV QV.obj)
    (first : ∀ K, ((H K).reindex (Over.forget U).op).Hom (HU (RU.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (h K)) (hU (RU.obj K)))
    (direct : ∀ K, ((H K).reindex (Over.forget V).op).Hom (HV (RV.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget V).op (h K)) (hV (RV.obj K)))
    (chain : PicardStackDiagram.LocalizedMaps HV hV id)
    (R : XU ⥤ XV) : Prop :=
  let k := (Over.forget U).op
  let l := (Over.map f).op
  let m := (Over.forget V).op
  have base : l ⋙ k = m := rfl
  ∃ (RD : DU ⥤ DV) (fac : QU ⋙ RD ≅ R ⋙ QV) (complexCompare : RU ⋙ R ≅ RV)
    (η : ∀ L, ((HU L).reindex l).Hom (HV (R.obj L))
      (PicardStackDiagram.reindexTransition l (hU L)) (hV (R.obj L))),
    PicardStackDiagram.IsNaturalRestriction l R RD fac
      (H := HU) (H' := HV) (h := hU) (h' := hV) (@FU) (@FV) η ∧
    ∀ K,
      PicardStackDiagram.IsCompositeRestriction k l
        (P := H K) (Q := HU (RU.obj K)) (R := HV (R.obj (RU.obj K))) (S := HV (RV.obj K))
        (hP := h K) (hQ := hU (RU.obj K)) (hR := hV (R.obj (RU.obj K))) (hS := hV (RV.obj K))
        (first := first K)
        (second := η (RU.obj K))
        (changeComplex := chain (complexCompare.hom.app K))
        (direct := Eq.mpr (congrArg (fun i => ((H K).reindex i).Hom (HV (RV.obj K))
          (PicardStackDiagram.reindexTransition i (h K)) (hV (RV.obj K))) base) (direct K))

-- The transports match the zero morphisms used by derived localization.

section AbelianSheaves




section Slice




end Slice

section Coherence



end Coherence

end AbelianSheaves

end HodgeAtoms.Stack
