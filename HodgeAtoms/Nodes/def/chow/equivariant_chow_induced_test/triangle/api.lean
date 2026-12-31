module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.change.atlas.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.equiv
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.cancel
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient T (W).stack (W).action
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action
set_option quotPrecheck false in
local notation "qHom" W:max X:max f:max =>
  stackActionQuotientMap T (W).stack (X).stack (W).action (X).action f

/-- The quotient identification of an induced identity test over a
restricted stack respects the map to the original action quotient. -/
theorem equivariantChowInducedTest_triangle
    (ρ : T ⟶ T) (X : AffineEquivariantDMStack ℂ 1) (j : ℤ)
    (cX : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X.stack X.action).val).action)
    (hcX : IsTorsorQuotientCoconeEvaluationId T X.stack (stackActionQuotientSliceStack T X.stack X.action)
      X.action cX (𝟙 _))
    (a : EdidinGrahamStablePair (K := ℂ) 1 j (X.restrictGroup ρ).toStackOver.chowDimension)
    (w : EquivariantChowTest X)
    (e : StackOver.Hom (Q w.source) (a.mixed (qMap (X.restrictGroup ρ))))
    (hi : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)) a w e) :
    Nonempty ((e.left ≫ (a.toQuotient (qMap (X.restrictGroup ρ))).left ≫
      (stackActionQuotientChangeGroupMap T ρ X.stack X.action cX).left :
        (Q w.source).X.toSchPseudofunctor ⟶ (Q X).X.toSchPseudofunctor) ≅
      (qHom w.source X w.hom).left) := by
  obtain ⟨cW, hcW⟩ := exists_identityEvaluationCocone_concrete T w.source.stack w.source.action
  let Z := X.restrictGroup ρ
  let R := AffineEquivariantDMStack.restrictGroup ρ w.source
  let r := AffineEquivariantDMStack.restrictGroupHom ρ w.hom
  let c : (Q R).X.toSchPseudofunctor ⟶ (Q w.source).X.toSchPseudofunctor := (stackActionQuotientChangeGroupMap T ρ w.source.stack w.source.action cW).left
  let d : (Q Z).X.toSchPseudofunctor ⟶ (Q X).X.toSchPseudofunctor := (stackActionQuotientChangeGroupMap T ρ X.stack X.action cX).left
  let π : (a.mixed (qMap Z)).X.toSchPseudofunctor ⟶ (Q Z).X.toSchPseudofunctor := (a.toQuotient (qMap Z)).left
  let v : (Q w.source).X.toSchPseudofunctor ⟶ (Q X).X.toSchPseudofunctor := (qHom w.source X w.hom).left
  let u : (Q R).X.toSchPseudofunctor ⟶ (Q Z).X.toSchPseudofunctor := (qHom R Z r).left
  obtain ⟨U, E, _, _, f, i, q, hf, hunit, ⟨hw⟩, hq, he, ⟨s, hs⟩, ⟨t, ht⟩⟩ := hi
  let p := coherentActionFibreProjection (yonedaGrp.obj T)
    (equivariantChowToPoint Z) (equivariantChowToPoint U) f
  let l : (Q E).X.toSchPseudofunctor ⟶ (Q R).X.toSchPseudofunctor := (qHom E R i).left
  let k := l ≫ c
  let q' : (Q E).X.toSchPseudofunctor ⟶ (a.mixed (qMap Z)).X.toSchPseudofunctor := q.left
  let e' : (Q w.source).X.toSchPseudofunctor ⟶ (a.mixed (qMap Z)).X.toSchPseudofunctor := e.left
  have hk : Nonempty (k ≫ e' ≅ q') := by
    let A : E.toStackOver.X.toSchPseudofunctor ⟶ (Q E).X.toSchPseudofunctor :=
      (stackActionQuotientAtlasMap T E.stack E.action).left
    let B : w.source.toStackOver.X.toSchPseudofunctor ⟶ (Q w.source).X.toSchPseudofunctor :=
      (stackActionQuotientAtlasMap T w.source.stack w.source.action).left
    let I : E.toStackOver.X.toSchPseudofunctor ⟶ w.source.toStackOver.X.toSchPseudofunctor :=
      (coherentActionUnderlyingMap T E.stack E.action R.stack R.action i).left
    obtain ⟨hi'⟩ := changeGroupMap_atlas_naturality ρ E.stack w.source.stack E.action w.source.action i cW hcW
    obtain ⟨ht'⟩ := nonempty_iso_of_modification_isIso t ht
    let m := qHom E R i
    let n := stackActionQuotientChangeGroupMap T ρ w.source.stack w.source.action cW
    let f' : StackOver.Hom (Q E) (a.mixed (qMap Z)) :=
      StackOver.Hom.mk' (𝒳 := Q E) (𝒴 := a.mixed (qMap Z)) (k ≫ e') (by
        intro V z
        exact (StackOver.Hom.str_app e V ((k.app ⟨op V⟩).toFunctor.obj z)).trans
          ((StackOver.Hom.str_app n V ((l.app ⟨op V⟩).toFunctor.obj z)).trans
            (StackOver.Hom.str_app m V z)))
    have hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    exact (quotientAtlas_rigid_equiv hT E.stack E.action _ ((Z.comparisons j).mixedDM a) f' q hq
      ((α_ A k e').symm ≪≫ Bicategory.whiskerRightIso hi' e' ≪≫ α_ I B e' ≪≫ ht'.symm))
  obtain ⟨hn⟩ := changeGroupMap_evaluation_naturality ρ w.source.stack X.stack w.source.action
    X.action w.hom cW cX hcW hcX
  obtain ⟨hc⟩ := stackActionQuotientMap_comp T E.stack R.stack Z.stack E.action R.action Z.action i r
  obtain ⟨hg⟩ := stackActionQuotientMap_congr T E.stack Z.stack E.action Z.action (i ≫ r) p
    (hw ≪≫ ρ_ p)
  obtain ⟨hp⟩ := nonempty_iso_of_modification_isIso s hs
  exact equivariantChowInducedTest_cancel q' e' k (π ≫ d) v hq he hk.some
    (α_ l c v ≪≫ Bicategory.whiskerLeftIso l hn ≪≫ (α_ l u d).symm ≪≫
      Bicategory.whiskerRightIso (hc ≪≫ hg ≪≫ hp.symm) d ≪≫ α_ q' π d)

end HodgeAtoms.Stack
