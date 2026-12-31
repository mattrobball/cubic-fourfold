module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.related_whisker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

private theorem nodalCellComparison {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (w : StackInGroupoids.Hom Y X) (m : StackInGroupoids.Hom Z Y)
    {g : StackInGroupoids.Hom Z X} (l : Cell(Z, X; g, m.vcomp w)) :
    etalePullbackCell hX hY hZ w m l =
      etaleModuleTwoIso l hX hZ ≪≫ etaleModuleCompIso w m hX hY hZ := by
  rw [etalePullbackCell_eq, etaleModuleTwoIso_eq, etaleModuleCompIso_eq]

private theorem nodalChartWhiskeredLift (U V : NodalSchemeChart f)
    {T T' : Scheme.{u}} (h : T' ⟶ T) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    (hu : Cell(schemeStack T', schemeStack U.curve;
        schemeStackMap (h ≫ k_U), (schemeStackMap h).vcomp (schemeStackMap k_U)))
    (hv : Cell(schemeStack T', schemeStack V.curve;
        schemeStackMap (h ≫ k_V), (schemeStackMap h).vcomp (schemeStackMap k_V))) :
    let A := nodalCommonPullbackOfCell U V T k_U k_V e
    let B := nodalCommonPullbackOfCell U V T' (h ≫ k_U) (h ≫ k_V)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hu U.toCurve ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_U) U.toCurve ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap h) e ≪≫
          (Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_V) V.toCurve).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hv.symm V.toCurve)
    ∃ m : B.val.curve ⟶ A.val.curve, m ≫ A.val.toU = B.val.toU ∧
      m ≫ A.val.toV = B.val.toV ∧ B.val.sect ≫ m = h ≫ A.val.sect ∧
      IsPullback m B.val.proj A.val.proj h := by
  intro A B
  let D := A.val
  let D' := B.val
  have hw : D'.toU ≫ U.family = (D'.proj ≫ h) ≫ (k_U ≫ U.family) := by
    rw [D'.sqU.w, Category.assoc, Category.assoc]
  let m := D.sqU.lift D'.toU (D'.proj ≫ h) hw
  have hm : m ≫ D.toU = D'.toU := D.sqU.lift_fst _ _ _
  have hp : m ≫ D.proj = D'.proj ≫ h := D.sqU.lift_snd _ _ _
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · have ha := A.property D'.curve m
    have hb := B.property D'.curve (𝟙 D'.curve)
    simp only [Category.id_comp] at hb
    rw [hp, hm] at ha
    exact nodalChartRelated_unique U V _
      (nodalChartRelated_whisker U V h k_U k_V e D'.proj D'.toU _ ha hu hv) hb
  · apply D.sqU.hom_ext
    · rw [Category.assoc, hm, D'.sect_toU, Category.assoc, D.sect_toU]
    · rw [Category.assoc, hp, ← Category.assoc, D'.sect_proj, Category.id_comp,
        Category.assoc, D.sect_proj, Category.comp_id]
  · exact IsPullback.of_right (by rw [hm, ← Category.assoc]; exact D'.sqU) hp D.sqU

local notation "DS[" T "]" => schemeStack_isDeligneMumford T
private theorem nodalSchemeCellComparison {C T T' : Scheme.{u}}
    (k : T ⟶ C) (h : T' ⟶ T)
    (l : Cell(schemeStack T', schemeStack C; schemeStackMap (h ≫ k),
      (schemeStackMap h).vcomp (schemeStackMap k))) :
    etalePullbackCell DS[C] DS[T] DS[T'] (schemeStackMap k) (schemeStackMap h) l =
      etaleModuleTwoIso l DM[C] DM[T'] ≪≫
        etaleModuleCompIso (schemeStackMap k) (schemeStackMap h) DM[C] DM[T] DM[T'] :=
  nodalCellComparison DS[C] DS[T] DS[T'] (schemeStackMap k) (schemeStackMap h) l

private theorem nodalTransitionWithCells (U V : NodalSchemeChart f)
    {T T' : Scheme.{u}} (h : T' ⟶ T) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (D : NodalCommonPullbackData U V T k_U k_V)
    (D' : NodalCommonPullbackData U V T' (h ≫ k_U) (h ≫ k_V))
    (m : D'.curve ⟶ D.curve) (hm : m ≫ D.toU = D'.toU) (hn : m ≫ D.toV = D'.toV)
    (hs : D'.sect ≫ m = h ≫ D.sect) (sq : IsPullback m D'.proj D.proj h) 
    (dU : IsDeligneMumford (schemeStack U.curve))
    (dV : IsDeligneMumford (schemeStack V.curve))
    (dT : IsDeligneMumford (schemeStack T))
    (dT' : IsDeligneMumford (schemeStack T')) :
    let hcellU : Cell(schemeStack T', schemeStack U.curve;
        schemeStackMap (h ≫ k_U), (schemeStackMap h).vcomp (schemeStackMap k_U)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack U.curve).toSchPseudofunctor))
        _ _ (schemeStackMap_comp_eq h k_U)
    let hcellV : Cell(schemeStack T', schemeStack V.curve;
        schemeStackMap (h ≫ k_V), (schemeStackMap h).vcomp (schemeStackMap k_V)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack V.curve).toSchPseudofunctor))
        _ _ (schemeStackMap_comp_eq h k_V)

    ∀ a b,
    a = etalePullbackCell (X := schemeStack U.curve) (Y := schemeStack T) (Z := schemeStack T') dU dT dT' (schemeStackMap k_U) (schemeStackMap h) hcellU →
    b = etalePullbackCell (X := schemeStack V.curve) (Y := schemeStack T) (Z := schemeStack T') dV dT dT' (schemeStackMap k_V) (schemeStackMap h) hcellV →
    (transitionOfCommonPullback D').hom =
      a.hom.app U.etaleLine ≫
        (P(E[schemeStackMap h, dT, dT'])).map
          (transitionOfCommonPullback D).hom ≫ b.inv.app V.etaleLine := by
  intro u v a b ha hb
  have edU : DS[U.curve] = dU := Subsingleton.elim _ _
  cases edU
  have edV : DS[V.curve] = dV := Subsingleton.elim _ _
  cases edV
  have edT : DS[T] = dT := Subsingleton.elim _ _
  cases edT
  have edT' : DS[T'] = dT' := Subsingleton.elim _ _
  cases edT'
  subst a b
  exact transitionOfCommonPullback_of_map h rfl rfl D D' m hm hn hs sq

private theorem nodalTransition_transport (U V : NodalSchemeChart f)
    {T T' : Scheme.{u}} (h : T' ⟶ T) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (D : NodalCommonPullbackData U V T k_U k_V)
    (D' : NodalCommonPullbackData U V T' (h ≫ k_U) (h ≫ k_V))
    (u : (P(E[schemeStackMap k_U, DM[U.curve], DM[T]])).obj U.etaleLine ⟶
      (P(E[schemeStackMap k_V, DM[V.curve], DM[T]])).obj V.etaleLine)
    (v : (P(E[schemeStackMap (h ≫ k_U), DM[U.curve], DM[T']])).obj U.etaleLine ⟶
      (P(E[schemeStackMap (h ≫ k_V), DM[V.curve], DM[T']])).obj V.etaleLine)
    (hu : u = (transitionOfCommonPullback D).hom)
    (hv : v = (transitionOfCommonPullback D').hom)
    (H : ∃ m : D'.curve ⟶ D.curve, m ≫ D.toU = D'.toU ∧
      m ≫ D.toV = D'.toV ∧ D'.sect ≫ m = h ≫ D.sect ∧
      IsPullback m D'.proj D.proj h) :
    let hcellU : Cell(schemeStack T', schemeStack U.curve;
        schemeStackMap (h ≫ k_U), (schemeStackMap h).vcomp (schemeStackMap k_U)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack U.curve).toSchPseudofunctor))
        _ _ (schemeStackMap_comp_eq h k_U)
    let hcellV : Cell(schemeStack T', schemeStack V.curve;
        schemeStackMap (h ≫ k_V), (schemeStackMap h).vcomp (schemeStackMap k_V)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack V.curve).toSchPseudofunctor))
        _ _ (schemeStackMap_comp_eq h k_V)
    v =
      (etaleModuleTwoIso hcellU DM[U.curve] DM[T'] ≪≫
          etaleModuleCompIso (schemeStackMap k_U) (schemeStackMap h) DM[U.curve] DM[T] DM[T']).hom.app U.etaleLine ≫
        (P(E[schemeStackMap h, DM[T], DM[T']])).map
          u ≫
        ((etaleModuleTwoIso hcellV DM[V.curve] DM[T'] ≪≫
          etaleModuleCompIso (schemeStackMap k_V) (schemeStackMap h) DM[V.curve] DM[T] DM[T']).inv.app V.etaleLine) := by
  intro a b
  subst u v
  exact nodalTransitionWithCells U V h k_U k_V D D' H.choose H.choose_spec.1
    H.choose_spec.2.1 H.choose_spec.2.2.1 H.choose_spec.2.2.2
    DM[U.curve] DM[V.curve] DM[T] DM[T'] _ _
    (nodalSchemeCellComparison k_U h a).symm (nodalSchemeCellComparison k_V h b).symm

private theorem nodalTransition_of_lift (U V : NodalSchemeChart f)
    {T T' : Scheme.{u}} (h : T' ⟶ T) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    ∀ (e' : Cell(schemeStack T', X; (schemeStackMap (h ≫ k_U)).vcomp U.toCurve,
      (schemeStackMap (h ≫ k_V)).vcomp V.toCurve)),
    let A := nodalCommonPullbackOfCell U V T k_U k_V e
    let B := nodalCommonPullbackOfCell U V T' (h ≫ k_U) (h ≫ k_V) e'
    (∃ m : B.val.curve ⟶ A.val.curve, m ≫ A.val.toU = B.val.toU ∧
      m ≫ A.val.toV = B.val.toV ∧ B.val.sect ≫ m = h ≫ A.val.sect ∧
      IsPullback m B.val.proj A.val.proj h) →
    let hcellU : Cell(schemeStack T', schemeStack U.curve;
        schemeStackMap (h ≫ k_U), (schemeStackMap h).vcomp (schemeStackMap k_U)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack U.curve).toSchPseudofunctor))
        _ _ (schemeStackMap_comp_eq h k_U)
    let hcellV : Cell(schemeStack T', schemeStack V.curve;
        schemeStackMap (h ≫ k_V), (schemeStackMap h).vcomp (schemeStackMap k_V)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack V.curve).toSchPseudofunctor))
        _ _ (schemeStackMap_comp_eq h k_V)
    (nodalChartTransitionOnScheme U V T' (h ≫ k_U) (h ≫ k_V) e').hom =
      (etaleModuleTwoIso hcellU DM[U.curve] DM[T'] ≪≫
          etaleModuleCompIso (schemeStackMap k_U) (schemeStackMap h) DM[U.curve] DM[T] DM[T']).hom.app U.etaleLine ≫
        (P(E[schemeStackMap h, DM[T], DM[T']])).map
          (nodalChartTransitionOnScheme U V T k_U k_V e).hom ≫
        ((etaleModuleTwoIso hcellV DM[V.curve] DM[T'] ≪≫
          etaleModuleCompIso (schemeStackMap k_V) (schemeStackMap h) DM[V.curve] DM[T] DM[T']).inv.app V.etaleLine) := by
  intro e' A B H
  exact nodalTransition_transport U V h k_U k_V A.val B.val
    (nodalChartTransitionOnScheme U V T k_U k_V e).hom
    (nodalChartTransitionOnScheme U V T' (h ≫ k_U) (h ≫ k_V) e').hom
    (congrArg Iso.hom (nodalChartTransitionOnScheme_def U V T k_U k_V e))
    (congrArg Iso.hom (nodalChartTransitionOnScheme_def U V T' _ _ e')) H

/-- The chosen line transition commutes with pullback along any map of test schemes via the canonical composition isomorphisms. -/
theorem nodalChartTransitionOnScheme_natural (U V : NodalSchemeChart f)
    {T T' : Scheme.{u}} (h : T' ⟶ T) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    let hcellU : Cell(schemeStack T', schemeStack U.curve;
        schemeStackMap (h ≫ k_U), (schemeStackMap h).vcomp (schemeStackMap k_U)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack U.curve).toSchPseudofunctor))
        _ _ (schemeStackMap_comp_eq h k_U)
    let hcellV : Cell(schemeStack T', schemeStack V.curve;
        schemeStackMap (h ≫ k_V), (schemeStackMap h).vcomp (schemeStackMap k_V)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack V.curve).toSchPseudofunctor))
        _ _ (schemeStackMap_comp_eq h k_V)
    (nodalChartTransitionOnScheme U V T' (h ≫ k_U) (h ≫ k_V)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hcellU U.toCurve ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_U) U.toCurve ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap h) e ≪≫
          (Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_V) V.toCurve).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hcellV.symm V.toCurve)).hom =
      (etaleModuleTwoIso hcellU DM[U.curve] DM[T'] ≪≫
          etaleModuleCompIso (schemeStackMap k_U) (schemeStackMap h) DM[U.curve] DM[T] DM[T']).hom.app U.etaleLine ≫
        (P(E[schemeStackMap h, DM[T], DM[T']])).map
          (nodalChartTransitionOnScheme U V T k_U k_V e).hom ≫
        ((etaleModuleTwoIso hcellV DM[V.curve] DM[T'] ≪≫
          etaleModuleCompIso (schemeStackMap k_V) (schemeStackMap h) DM[V.curve] DM[T] DM[T']).inv.app V.etaleLine) := by
  intro hu hv
  apply nodalTransition_of_lift U V h k_U k_V e
  exact nodalChartWhiskeredLift U V h k_U k_V e hu hv
end HodgeAtoms


