module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_group_label
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
import all HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.neutral_total
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.comparisons
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.action_realization
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Tₛ" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Fₛ" => (StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2)
local notation "hFₛ" => (D.inclusion.isDM.1)
local notation "Wₛ" => (R.moving.weights)
local notation "aₛ" => (trivialDmStackGroupAction Tₛ D.inclusion.stack)
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action

attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
  stackActionQuotientAtlasMap stackActionQuotientForget stackActionQuotient
set_option pp.maxSteps 450
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

open Bicategory in
private theorem markedAtlasRouteTransport {B : Type*} [Bicategory B]
    {K Y Z V W : B} (τ : K ⟶ Y) (m : Y ⟶ Z) (f g : Z ⟶ V) (h : V ⟶ W)
    {a b : Y ⟶ V} (ha : m ≫ f = a) (hs : m ≫ g = b)
    {u v : K ⟶ V} (ht : τ ≫ b = v) (after : u ≅ τ ≫ a)
    (cell : f ≫ h ≅ g ≫ h) :
    let c := whiskerRightIso (eqToIso ha.symm) h ≪≫ α_ m f h ≪≫
      whiskerLeftIso m cell ≪≫ (α_ m g h).symm ≪≫ whiskerRightIso (eqToIso hs) h
    let aft := after ≪≫ whiskerLeftIso τ (eqToIso ha.symm) ≪≫ (α_ τ m f).symm
    let bef := eqToIso ht.symm ≪≫ whiskerLeftIso τ (eqToIso hs.symm) ≪≫ (α_ τ m g).symm
    ∀ {rhs : u ≫ h ⟶ v ≫ h},
    (whiskerRightIso after h ≪≫ α_ τ a h ≪≫ whiskerLeftIso τ c ≪≫
      (α_ τ b h).symm ≪≫ eqToIso (congrArg (· ≫ h) ht)).hom = rhs →
    (whiskerRightIso aft h ≪≫ α_ (τ ≫ m) f h ≪≫ whiskerLeftIso (τ ≫ m) cell ≪≫
      (α_ (τ ≫ m) g h).symm ≪≫ whiskerRightIso bef.symm h).hom = rhs := by
  intro c aft bef
  intro rhs route
  refine Eq.trans ?_ route
  dsimp only [c, aft, bef]
  subst a b v
  simp only [eqToIso_refl, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv]

  bicategory

attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension sliceExtensionTotalComparison
private theorem mixedAtlasOfPrescribedLabel {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action),
      ∀ i : ℤ,
        let I := EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension
        ∀ (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
        let F := quotientSlice T.X (Over.mk (𝟙 S))
        let atlas := (stackActionQuotientAtlasMap T X.stack X.action).left
        (∀ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
          (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
          (_ : ∀ x, ∃ h, (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj F).map (E.hom.app x) = eqToHom h)
          (β : (atlas ≫ q.left : M.X.toSchPseudofunctor ⟶ sliceExtension F) ≅ M.toBase ≫ n),
          AtlasGroupLabel T M act atlas q.left n E β actAtlasCell) →
        ∀ a : I,
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    IsDeligneMumford P.X ∧
    ∃ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left))
      (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul)),
      IsTwoCartesianWithCell (a.toQuotient q).left
          (stackActionQuotientAtlasMap T X.stack X.action).left cover p sqAtlas ∧
      IsTwoCartesianWithCell M.toBase t p u e ∧
      a.atlasRouteEquality X act p e sqAtlas afterAction actAtlasCell := by
  intro S T M q act ha i I c F A label a P U z u t cover
  refine (neutralTotalMarking T).elim fun n w => ?_
  refine w.elim fun E w => ?_
  have he := w
  refine (mixedAtlasLabelledCell X act ha n E he).elim fun β w => ?_
  refine w.elim fun _ w => ?_
  have hc := w.1
  have hl := label n E he β
  refine (markedTorsorProjectionSquare T n E he
    (⟨a.pair.quotient, U⟩ : F.CoGrothendieck) a.classifying.left a.classifies.some).elim fun counitMap w => ?_
  have hcounitMap := w.1
  have w := w.2
  refine w.elim fun hf w => ?_
  refine w.elim fun hs w => ?_
  have H := w.some
  refine (doublePullbackAtlas_coherence
    (U := schemeStack U.E.left) (B := schemeStack a.pair.quotient.left)
    (Q := (stackActionQuotient T X.stack X.action).X) (X := M.X)
    (S := schemeStack S) (D := (quotientStackOver T.X (Over.mk (𝟙 S))).X)
    (schemeStackMap U.π.left) t a.classifying.left n q.left
    (stackActionQuotientAtlasMap T X.stack X.action).left M.toBase H.cell β H.cartesian hc).elim fun p w => ?_
  refine w.elim fun chartCell w => ?_
  refine w.elim fun e w => ?_
  have hchartCell := w.1
  have het := w.2.1
  have hcorner := w.2.2
  refine (mixedAtlasLabelOverlap X act ha n E he β c hc hl a
    counitMap hcounitMap hf hs H p e chartCell hcorner).elim fun after w => ?_
  have route := w
  exact ⟨dmStackFibreProduct_isDeligneMumford z (schemeStackMap U.π.left)
    ((X.comparisons i).mixedDM a).1 (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _), p, e, chartCell, after, hchartCell, het, route⟩

/-- A labelled action cell on the fixed quotient gives a marked Cartesian atlas
and compatible overlap over any good pair, independently of its stable-range indices. -/
theorem fixedMarkedAtlas_of_label
    (T' : Grp (Over Sₖ)) (eG : T' ≅ Tgrp)
    (w : StackActionQuotientLabelledCellWitness Tgrp D.inclusion.stack T' eG
      (groupSchemeActionProjectionPseudofunctor T'.X Fₛ)
      (trivialDmStackGroupAction T' D.inclusion.stack).smul rfl rfl)
    {i d : ℤ} (a₀ : EdidinGrahamStablePair (K := k) 1 i d) :
    let S := Sₖ
    let T := Tgrp
    let X := D.inclusion.stack
    let A := trivialCoherentAction (yonedaGrp.obj T) X.val
    let M := StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2
    let q := stackActionQuotientForget T X A
    let act := trivialDmStackGroupAction T' D.inclusion.stack
    let proj := groupSchemeActionProjectionPseudofunctor T'.X M
    let atlas := (stackActionQuotientAtlasMap T X A).left
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let m := groupSchemeActionProductChangeGroup eG.inv.hom.hom M
    let a := trivialDmStackGroupAction T X
    let pr := groupSchemeActionProjectionPseudofunctor T.X M
    let hs : m.vcomp proj = pr := groupSchemeActionProductChangeGroup_snd eG.inv.hom.hom M
    let ha : m.vcomp act.smul = a.smul :=
      (congrArg m.vcomp (trivialDmStackGroupAction_smul_eq_proj T' X)).trans
        (hs.trans (trivialDmStackGroupAction_smul_eq_proj T X).symm)
    let c := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso ha.symm) atlas ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) m act.smul atlas ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m w.cell.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) m proj atlas).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hs) atlas
    (∀ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (_ : ∀ x, ∃ h, (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj F).map (E.hom.app x) = eqToHom h)
      (β : (atlas ≫ q.left : M.X.toSchPseudofunctor ⟶ sliceExtension F) ≅ M.toBase ≫ n),
      AtlasGroupLabel T M a atlas q.left n E β c) →
    let a := a₀
    let toQ := (a.toQuotient q).left
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    IsDeligneMumford P.X ∧
    ∃ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X A).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X A).left))
      (O : DmTorsorActionOverlap (X := M) (G := T'.X) cover p act),
      IsTwoCartesianWithCell (a.toQuotient q).left atlas cover p sqAtlas ∧
      IsTwoCartesianWithCell M.toBase t p u e ∧
      O.transition.vcomp (actFst (G := T'.X) M.toBase) =
        (a.cechGroupTransition q).vcomp (schemeStackMap eG.inv.hom.hom.left) ∧
      let first := TauCeti.Stack.twoFiberProduct.fst.{1,0} cover cover
      let second := TauCeti.Stack.twoFiberProduct.snd.{1,0} cover cover
      O.transition.vcomp proj = first.vcomp p ∧
      let routeA := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) O.afterAction atlas ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) O.transition act.smul atlas ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O.transition w.cell.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) O.transition proj atlas).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) O.before.symm atlas
      let routeB := Bicategory.associator (B := SchPseudofunctor.{0}) second p atlas ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) second sqAtlas.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) second cover toQ).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm cover cover).symm toQ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) first cover toQ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) first sqAtlas ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) first p atlas).symm
      routeA.hom = routeB.hom := by
  let cell := w.cell.symm
  intro S T X A M q act proj atlas F m a pr hs ha c label orig toQ P U z u t cover
  let Y := D.fixed
  let j := Y.toStackOver.chowDimension + 1
  let pair : EdidinGrahamStablePair (K := k) 1 j Y.toStackOver.chowDimension :=
    ⟨a₀.codim, by unfold j; omega, a₀.pair, a₀.classifying, a₀.classifies⟩
  have real := trivialDmStackGroupAction_realizes T X
  refine (mixedAtlasOfPrescribedLabel Y a real j c label pair).elim fun hdm charts => ?_
  refine charts.elim fun p charts => ?_
  refine charts.elim fun e charts => ?_
  refine charts.elim fun chartCell charts => ?_
  refine charts.elim fun after charts => ?_
  have w := charts.2.2
  let τ := pair.cechActionTransition q M p e
  let O : DmTorsorActionOverlap (X := M) (G := T'.X) cover p act :=
    ⟨τ.val.vcomp m,
      eqToIso τ.property.2.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) τ.val (eqToIso hs.symm) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) τ.val m proj).symm,
      after ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) τ.val (eqToIso ha.symm) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) τ.val m act.smul).symm⟩
  refine ⟨hdm, p, e, chartCell, O, charts.1, charts.2.1, ?_, ?_, ?_⟩
  · refine (strongTrans_vcomp_assoc τ.val m (actFst (G := T'.X) M.toBase)).trans ?_
    refine (congrArg τ.val.vcomp (groupSchemeActionProductChangeGroup_fst eG.inv.hom.hom M)).trans ?_
    exact (strongTrans_vcomp_assoc τ.val (actFst (G := T.X) M.toBase)
      (schemeStackMap eG.inv.hom.hom.left)).symm.trans
      (congrArg (fun f => f.vcomp (schemeStackMap eG.inv.hom.hom.left)) τ.property.1)
  · exact (strongTrans_vcomp_assoc τ.val m proj).trans ((congrArg τ.val.vcomp hs).trans τ.property.2)
  · intro routeA routeB
    dsimp only [routeA, O]
    exact markedAtlasRouteTransport (B := SchPseudofunctor.{0}) τ.val m act.smul proj atlas
      ha hs τ.property.2 after cell (rhs := routeB.hom) w

end HodgeAtoms
