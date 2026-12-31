module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.transitionPullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.transitionPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "DM[" T "]" => schemeStack_isDeligneMumford T
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Unfolding equation for `transitionOfCommonPullback`. -/
theorem transitionOfCommonPullback_def {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {T : Scheme.{u}} {k_U : T ⟶ U.curve} {k_V : T ⟶ V.curve}
    (D : NodalCommonPullbackData U V T k_U k_V) :
    let cU : Cell(schemeStack T, schemeStack U.curve;
        schemeStackMap k_U, (schemeStackMap D.sect).vcomp (schemeStackMap D.toU)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T).toSchPseudofunctor)
        (G := (schemeStack U.curve).toSchPseudofunctor))
        _ _ ((schemeStackMap_comp_eq D.sect D.toU).symm.trans (congrArg schemeStackMap D.sect_toU)).symm
    let cV : Cell(schemeStack T, schemeStack V.curve;
        schemeStackMap k_V, (schemeStackMap D.sect).vcomp (schemeStackMap D.toV)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T).toSchPseudofunctor)
        (G := (schemeStack V.curve).toSchPseudofunctor))
        _ _ ((schemeStackMap_comp_eq D.sect D.toV).symm.trans (congrArg schemeStackMap D.sect_toV)).symm
    let mid : (Sheaf.modulePullback (Oet[schemeStack U.curve]) (Oet[schemeStack D.curve])
          E[schemeStackMap D.toU, DM[U.curve], DM[D.curve]]).obj U.etaleLine ≅
        (Sheaf.modulePullback (Oet[schemeStack V.curve]) (Oet[schemeStack D.curve])
          E[schemeStackMap D.toV, DM[V.curve], DM[D.curve]]).obj V.etaleLine :=
      schemeNodalEtaleLineBaseChangeIso U.prestable D.sqU ≪≫
        (schemeNodalEtaleLineBaseChangeIso V.prestable D.sqV).symm
    transitionOfCommonPullback D =
      (etalePullbackCell DM[U.curve] DM[D.curve] DM[T]
          (schemeStackMap D.toU) (schemeStackMap D.sect) cU).app U.etaleLine ≪≫
        (Sheaf.modulePullback (Oet[schemeStack D.curve]) (Oet[schemeStack T])
          E[schemeStackMap D.sect, DM[D.curve], DM[T]]).mapIso mid ≪≫
        ((etalePullbackCell DM[V.curve] DM[D.curve] DM[T]
          (schemeStackMap D.toV) (schemeStackMap D.sect) cV).app V.etaleLine).symm := by
  apply Iso.ext
  dsimp only [transitionOfCommonPullback, commonPullbackMid, baseChangeEtaleIso,
    cellOfEq, schemeStackMap_vcomp_eq, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv]

/-- When one curve projection factors through the other by a cartesian map, the
transition is the base change comparison transported across the identity pullback. -/
theorem transitionOfCommonPullback_refinement {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {k : V.curve ⟶ U.curve} {g : V.base ⟶ U.base}
    (sq : IsPullback k V.family U.family g)
    (D : NodalCommonPullbackData U V V.curve k (𝟙 V.curve))
    (hk : D.toV ≫ k = D.toU) :
    let c : Cell(schemeStack V.curve, schemeStack U.curve;
        schemeStackMap k, (schemeStackMap (𝟙 V.curve)).vcomp (schemeStackMap k)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V.curve).toSchPseudofunctor)
        (G := (schemeStack U.curve).toSchPseudofunctor))
        _ _ ((schemeStackMap_comp_eq (𝟙 V.curve) k).symm.trans
          (congrArg schemeStackMap (Category.id_comp k))).symm
    (transitionOfCommonPullback D).hom =
      (etalePullbackCell DM[U.curve] DM[V.curve] DM[V.curve] (schemeStackMap k)
        (schemeStackMap (𝟙 V.curve)) c).hom.app U.etaleLine ≫
        (etalePullback DM[V.curve] DM[V.curve] (schemeStackMap (𝟙 V.curve))).map
          (schemeNodalEtaleLineBaseChangeIso U.prestable sq).hom := by
  intro c
  let l := cellOfEq (schemeStackMap_vcomp_eq hk).symm
  let a := cellOfEq (schemeStackMap_vcomp_eq D.sect_toU).symm
  let b := cellOfEq (schemeStackMap_vcomp_eq D.sect_toV).symm
  let t := (baseChangeEtaleIso U.prestable sq).hom
  have hmid : (commonPullbackMid D).hom =
      (etalePullbackCell DM[U.curve] DM[V.curve] DM[D.curve]
        (schemeStackMap k) (schemeStackMap D.toV) l).hom.app U.etaleLine ≫
        (etalePullback DM[V.curve] DM[D.curve] (schemeStackMap D.toV)).map t := by
    rw [commonPullbackMid, Iso.trans_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc]
    exact (baseChange_pullback_leg_etale U.prestable (by rw [Category.id_comp, sq.w])
      hk sq D.sqU D.sqV V.prestable).symm
  have hpaste := etalePullbackCell_paste DM[U.curve] DM[V.curve] DM[D.curve] DM[V.curve]
    (schemeStackMap k) (schemeStackMap D.toV) l (schemeStackMap D.sect) b a c
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) U.etaleLine
  have hnat := (etalePullbackCell DM[V.curve] DM[D.curve] DM[V.curve]
    (schemeStackMap D.toV) (schemeStackMap D.sect) b).hom.naturality t
  dsimp only [Functor.comp_map] at hnat
  rw [transitionOfCommonPullback_hom, hmid, Functor.map_comp, Category.assoc,
    ← Category.assoc ((etalePullbackCell DM[U.curve] DM[D.curve] DM[V.curve] _ _ _).hom.app _),
    ← hpaste, Category.assoc, ← Category.assoc ((etalePullbackCell DM[V.curve] DM[D.curve] DM[V.curve] _ _ _).hom.app _),
    ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rfl

end HodgeAtoms
