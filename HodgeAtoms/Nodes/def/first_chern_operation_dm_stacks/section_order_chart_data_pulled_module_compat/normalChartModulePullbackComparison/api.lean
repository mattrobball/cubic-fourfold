module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Unfolding lemma for the normalized chart pullback comparison: the sealed
predicate equals its defining forall statement (the mate formula on section
pairs agreeing with slice-chart arrows). Rewrite with this lemma to unfold
the predicate at a hypothesis, or to prove it from the mate formula. -/
@[blueprint "HodgeAtoms.Stack.normalChartModulePullbackComparison_apply"]
alias normalChartModulePullbackComparison_apply :=
  normalChartModulePullbackComparison.eq_def

/-- Restriction to a slice followed by chart transport is pushforward
along the composite site functor with the chart's scalar map. -/
theorem normalChartSliceModules_overFunctor {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor
    letI := sliceChartDense hX Z
    let H := sliceChartFunctor hX Z ⋙ Over.forget Z
    letI : H.IsContinuous K J := Functor.isContinuous_comp _ _ K (J.over Z) J
    let t : ringCatSheaf T ⟶ (H.sheafPushforwardContinuous RingCat.{u + 1} K J).obj
        (ringCatSheaf R) := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map
          (normalChartSliceStructureIso hX Z).inv
    SheafOfModules.pushforward.{u + 1} t =
      SheafOfModules.overFunctor (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z := by
  rfl

attribute [local irreducible] Sheaf.modulePullbackDirectImageAdjunction Sheaf.modulePullback
  Sheaf.moduleDirectImage SheafOfModules.pullback
private theorem normalChartMateCondition_of_geometry {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let Y := ofAlgSpace Z.V
    let hY := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hY
    let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology Y.toSchPseudofunctor
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
    letI := sliceChartDense hX Z
    let H := sliceChartFunctor hX Z ⋙ Over.forget Z
    letI : H.IsContinuous K J := Functor.isContinuous_comp _ _ K (J.over Z) J
    ∀ (e : η.geometric.L ≅ H.sheafPushforwardContinuous (Type (u + 1)) K J)
      (Φ : Sheaf.modulePullback R T η ≅ res)
      (adj : Sheaf.modulePullback R T η ⊣ Sheaf.moduleDirectImage η)
      (idG : Sheaf.moduleDirectImage η ⋙ U ≅
        (SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})) ⋙ η.geometric.R)
      (hadj : adj = Sheaf.modulePullbackDirectImageAdjunction R T η)
      (hid : idG = eqToIso (Sheaf.moduleDirectImage_comp_underlying η)),
    (∀ (adj : Sheaf.modulePullback R T η ⊣ Sheaf.moduleDirectImage η),
      adj = Sheaf.modulePullbackDirectImageAdjunction R T η → ∀ M,
      HEq (U.map (adj.homEquiv M (res.obj M)
        (Φ.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying η)).hom.app (res.obj M))
        (η.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M)))) →
    (∀ (A : Sheaf J (Type (u + 1))) V W (a : A.obj.obj (op V))
      (s : ((sectionPairFunctor Z.v hX hY).obj V).obj.obj (op W)),
      ((η.geometric.adj.homEquiv A _ (e.hom.app A)).hom.app (op V) a).hom.app (op W) s =
        A.obj.map (show sliceChartObj Z W ⟶ V from EtaleSiteHom.mk s.1 s.2.symm).op a) →
    normalChartMateCondition hX Z adj idG Φ := by
  dsimp only
  intro e Φ adj idG hadj hid hm hs
  let Y := ofAlgSpace Z.V
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology Y.toSchPseudofunctor
  let R := structureSheafCommRing X.toSchPseudofunctor
  let η := inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V)
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
  let H := sliceChartFunctor hX Z ⋙ Over.forget Z
  refine normalChartMateCondition_intro hX Z adj idG Φ ?_
  intro C' pairs' M V W f x s hφ hα
  have hk : (show sliceChartObj Z W ⟶ V from EtaleSiteHom.mk s.1 s.2.symm) = f :=
    EtaleSiteHom.ext_α hφ hα
  have a := hm adj hadj M
  intro mate onTypes
  have b := hs (U.obj M) V W x s
  have c : M.val.map (show sliceChartObj Z W ⟶ V from EtaleSiteHom.mk s.1 s.2.symm).op x =
      M.val.map f.op x := congrArg (fun k : sliceChartObj Z W ⟶ V => M.val.map k.op x) hk
  let hd := sliceChartDense hX Z
  let : H.IsContinuous K J := Functor.isContinuous_comp _ _ K (J.over Z) J
  let ev := fun k : U.obj M ⟶ η.geometric.R.obj
      ((H.sheafPushforwardContinuous (Type (u + 1)) K J).obj (U.obj M)) =>
    (k.hom.app (op V) x).hom.app (op W) s
  have h : onTypes = η.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M)) := by
    -- Expand only local names before splitting congruence. This keeps the
    -- kernel from reducing the full pullback to compare instance proofs.
    conv =>
      lhs
      unfold onTypes mate
    rw [hid]
    refine eq_of_heq (HEq.trans ?_ a)
    refine CategoryStruct.comp.hcongr_7 _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_
    · rfl
    · rfl
    · rfl
    · as_aux_lemma => rfl
    · as_aux_lemma => rfl
    · refine CategoryTheory.Functor.map.hcongr_8 _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_
      all_goals as_aux_lemma => rfl
    · as_aux_lemma => rfl
  clear_value onTypes
  exact (congrArg ev h).trans (b.trans c)


/-- A chart comparison is normalized if its underlying mate agrees with a
geometric mate computing restriction on section pairs. -/
theorem normalChartModulePullbackComparison_of_mate {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let Y := ofAlgSpace Z.V
    let hY := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hY
    let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology Y.toSchPseudofunctor
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
    letI := sliceChartDense hX Z
    let H := sliceChartFunctor hX Z ⋙ Over.forget Z
    letI : H.IsContinuous K J := Functor.isContinuous_comp _ _ K (J.over Z) J
    ∀ (e : η.geometric.L ≅ H.sheafPushforwardContinuous (Type (u + 1)) K J)
      (Φ : Sheaf.modulePullback R T η ≅ res),
    (∀ (adj : Sheaf.modulePullback R T η ⊣ Sheaf.moduleDirectImage η),
      adj = Sheaf.modulePullbackDirectImageAdjunction R T η → ∀ M,
      HEq (U.map (adj.homEquiv M (res.obj M)
        (Φ.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying η)).hom.app (res.obj M))
        (η.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M)))) →
    (∀ (A : Sheaf J (Type (u + 1))) V W (a : A.obj.obj (op V))
      (s : ((sectionPairFunctor Z.v hX hY).obj V).obj.obj (op W)),
      ((η.geometric.adj.homEquiv A _ (e.hom.app A)).hom.app (op V) a).hom.app (op W) s =
        A.obj.map (show sliceChartObj Z W ⟶ V from EtaleSiteHom.mk s.1 s.2.symm).op a) →
    normalChartModulePullbackComparison hX Z Φ := by
  dsimp only
  intro e Φ hm hs
  refine Eq.mpr (congrFun (normalChartModulePullbackComparison.eq_def hX Z) Φ) ?_
  intro J' K' U' adj idG C pairs
  have hadj : adj = Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V)) := by
    exact Sheaf.modulePullbackAdjunction_congr
      (inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V))
      _ _ _ _ _ _ _ _
  have hid : idG = eqToIso (Sheaf.moduleDirectImage_comp_underlying
      (inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V))) := by
    rfl
  clear_value adj idG
  exact normalChartMateCondition_of_geometry hX Z e Φ adj idG hadj hid hm hs


private theorem normalChartMateCondition_named_eval
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let Y := ofAlgSpace Z.V
    let hY := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hY
    let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    let UT := SheafOfModules.toSheaf (ringCatSheaf T) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    ∀ (Φ : Sheaf.modulePullback R T η ≅ res)
      (adj : Sheaf.modulePullback R T η ⊣ Sheaf.moduleDirectImage η)
      (idG : Sheaf.moduleDirectImage η ⋙ U ≅ UT ⋙ η.geometric.R),
      adj = Sheaf.modulePullbackDirectImageAdjunction R T η →
      idG = eqToIso (Sheaf.moduleDirectImage_comp_underlying η) →
      normalChartMateCondition hX Z adj idG Φ →
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf R))
        (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (f : ((sliceChartFunctor hX Z).obj W).left ⟶ V) (x : M.val.obj (op V))
        (s : ((sectionPairFunctor Z.v hX hY).obj V).obj.obj (op W)),
        s.1 = f.φ →
        (∀ (Q : Scheme.{u}ᵒᵖ) (z : W.V.obj.obj Q),
          HEq (((Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨Q⟩).hom.toNatTrans).app
            (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
        (((Sheaf.modulePullbackMateOnTypes η M (res.obj M) (Φ.hom.app M)).hom.app (op V) x).hom.app (op W) s) =
          M.val.map f.op x := by
  intro Y hY R T η res U UT Φ adj idG hadj hid hc M V W f x s hφ hα
  have hs := normalChartMateCondition_elim hX Z adj idG Φ hc M V W f x s hφ hα
  have hm := Sheaf.modulePullbackMateOnTypes_of_adj η adj hadj idG hid M (res.obj M) (Φ.hom.app M)
  let raw : U.obj M ⟶ η.geometric.R.obj (UT.obj (res.obj M)) :=
    U.map (adj.homEquiv M (res.obj M) (Φ.hom.app M)) ≫ idG.hom.app (res.obj M)
  have hm' : Sheaf.modulePullbackMateOnTypes η M (res.obj M) (Φ.hom.app M) = raw := by
    exact hm
  let ev := fun k : U.obj M ⟶ η.geometric.R.obj (UT.obj (res.obj M)) =>
    (k.hom.app (op V) x).hom.app (op W) s
  have hsec : ev raw = M.val.map f.op x := by
    exact hs
  exact (congrArg ev hm').trans hsec

/-- The underlying mate of a normalized chart comparison restricts sections
along an agreeing section pair. -/
@[blueprint "normal_chart_module_pullback_normalized_eval"]
theorem normalChartModulePullbackComparison_normalized_eval
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let Y := ofAlgSpace Z.V
    let hY := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hY
    let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    ∀ (Φ : Sheaf.modulePullback R T η ≅ res), normalChartModulePullbackComparison hX Z Φ →
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf R))
        (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (f : ((sliceChartFunctor hX Z).obj W).left ⟶ V) (x : M.val.obj (op V))
        (s : ((sectionPairFunctor Z.v hX hY).obj V).obj.obj (op W)),
        s.1 = f.φ →
        (∀ (Q : Scheme.{u}ᵒᵖ) (z : W.V.obj.obj Q),
          HEq (((Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨Q⟩).hom.toNatTrans).app
            (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
        (((Sheaf.modulePullbackMateOnTypes η M (res.obj M) (Φ.hom.app M)).hom.app (op V) x).hom.app (op W) s) =
          M.val.map f.op x := by
  intro Y hY R T η res Φ hΦ M V W f x s hφ hα
  let adj := Sheaf.modulePullbackDirectImageAdjunction R T η
  let idG := eqToIso (Sheaf.moduleDirectImage_comp_underlying η)
  have hadj : adj = Sheaf.modulePullbackDirectImageAdjunction R T η := rfl
  have hid : idG = eqToIso (Sheaf.moduleDirectImage_comp_underlying η) := rfl
  have hc : normalChartMateCondition hX Z adj idG Φ := by
    have hp := Eq.mp (congrFun (normalChartModulePullbackComparison.eq_def hX Z) Φ) hΦ
    exact hp
  clear_value adj idG
  exact normalChartMateCondition_named_eval hX Z Φ adj idG hadj hid hc M V W f x s hφ hα

end HodgeAtoms.Stack
