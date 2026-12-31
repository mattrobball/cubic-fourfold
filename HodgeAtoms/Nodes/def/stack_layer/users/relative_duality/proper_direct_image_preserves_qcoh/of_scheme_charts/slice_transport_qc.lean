module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_qcoh_reflects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- A module on the étale slice of a Deligne–Mumford stack `X` at an étale chart `Z` is
quasi-coherent exactly when its transport to the small étale site of the chart's algebraic
space is quasi-coherent. This is transport of quasi-coherence along an equivalence of
ringed sites: pullback preserves quasi-coherence in both directions (Stacks Project,
Modules on Sites, Lemma 18.23.4, Tag 03DO, item 6). -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc"]
theorem normalChartSliceModules_isQuasicoherent_iff {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z))) :
    N.IsQuasicoherent ↔ ((normalChartSliceModules hX Z).obj N).IsQuasicoherent := by
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let U_Z := (ofAlgSpace Z.V).toSchPseudofunctor
  let R_Z := structureSheafCommRing U_Z
  let J_X := etaleTopology X.toSchPseudofunctor
  let J_Z := etaleTopology U_Z
  obtain ⟨η, ε, -, -⟩ := sliceSiteInverse hX Z
  let eSlice : AlgebraicSpaceEtaleObject U_Z ≌ Over Z :=
    CategoryTheory.Equivalence.mk (sliceChartFunctor hX Z) (sliceForgetFunctor hX Z)
      η.symm ε
  haveI : (sliceChartFunctor hX Z).IsDenseSubsite J_Z (J_X.over Z) :=
    sliceChartDense hX Z
  haveI : eSlice.functor.IsContinuous J_Z (J_X.over Z) :=
    inferInstanceAs ((sliceChartFunctor hX Z).IsContinuous J_Z (J_X.over Z))
  haveI : eSlice.functor.IsCocontinuous J_Z (J_X.over Z) :=
    inferInstanceAs ((sliceChartFunctor hX Z).IsCocontinuous J_Z (J_X.over Z))
  haveI : eSlice.inverse.IsContinuous (J_X.over Z) J_Z :=
    eSlice.toAdjunction.isContinuous_of_isCocontinuous J_Z (J_X.over Z)
  let φ₃ : ringCatSheaf R_Z ⟶
      (eSlice.functor.sheafPushforwardContinuous RingCat.{u + 1} J_Z (J_X.over Z)).obj
        (ringCatSheaf (R_X.over Z)) :=
    (sheafCompose J_Z (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hX Z).inv
  haveI : IsIso φ₃ :=
    Functor.map_isIso (sheafCompose J_Z (forget₂ CommRingCat RingCat.{u + 1}))
      (normalChartSliceStructureIso hX Z).inv
  let adj := eSlice.toAdjunction
  let shAdj := adj.sheafPushforwardContinuous (E := RingCat.{u + 1}) J_Z (J_X.over Z)
  let ψ₃ : ringCatSheaf (R_X.over Z) ⟶
      (eSlice.inverse.sheafPushforwardContinuous RingCat.{u + 1} (J_X.over Z) J_Z).obj
        (ringCatSheaf R_Z) :=
    shAdj.unit.app (ringCatSheaf (R_X.over Z)) ≫
      (eSlice.inverse.sheafPushforwardContinuous RingCat.{u + 1} (J_X.over Z) J_Z).map
        (inv φ₃)
  haveI : IsIso ψ₃ := by
    haveI : IsIso (shAdj.unit.app (ringCatSheaf (R_X.over Z))) := by infer_instance
    infer_instance
  have H₁ : Functor.whiskerRight (NatTrans.op eSlice.counit) (ringCatSheaf (R_X.over Z)).obj =
      ψ₃.hom ≫ eSlice.inverse.op.whiskerLeft φ₃.hom := by
    ext U : 2
    simp [ψ₃, shAdj, adj, Adjunction.sheafPushforwardContinuous_unit_app_hom_app]
  have H₂ : φ₃.hom ≫ eSlice.functor.op.whiskerLeft ψ₃.hom ≫
      Functor.whiskerRight (NatTrans.op eSlice.unit) (ringCatSheaf R_Z).obj =
      𝟙 (ringCatSheaf R_Z).obj := by
    ext U : 2
    have hn : ((inv φ₃).hom.app (Opposite.op (eSlice.inverse.obj (eSlice.functor.obj (Opposite.unop U))))) ≫
        (ringCatSheaf R_Z).obj.map (eSlice.unit.app (Opposite.unop U)).op =
        (ringCatSheaf (R_X.over Z)).obj.map
          (eSlice.functor.map (eSlice.unit.app (Opposite.unop U))).op ≫
          (inv φ₃).hom.app U :=
      ((inv φ₃).hom.naturality (eSlice.unit.app (Opposite.unop U)).op).symm
    have htri : eSlice.functor.map (eSlice.unit.app (Opposite.unop U)) ≫
        adj.counit.app (eSlice.functor.obj (Opposite.unop U)) = 𝟙 _ :=
      adj.left_triangle_components _
    dsimp only [Functor.id_obj] at htri
    change φ₃.hom.app U ≫
        ((ringCatSheaf (R_X.over Z)).obj.map
          (adj.counit.app (eSlice.functor.obj (Opposite.unop U))).op ≫
          (inv φ₃).hom.app (Opposite.op (eSlice.inverse.obj (eSlice.functor.obj (Opposite.unop U))))) ≫
          (ringCatSheaf R_Z).obj.map (eSlice.unit.app (Opposite.unop U)).op = 𝟙 _
    have hid : (ringCatSheaf (R_X.over Z)).obj.map
        (eSlice.functor.map (eSlice.unit.app (Opposite.unop U)) ≫
          adj.counit.app (eSlice.functor.obj (Opposite.unop U))).op =
        𝟙 ((ringCatSheaf (R_X.over Z)).obj.obj
          (Opposite.op (eSlice.functor.obj (Opposite.unop U)))) := by
      rw [htri]
      exact (ringCatSheaf (R_X.over Z)).obj.map_id (Opposite.op (eSlice.functor.obj (Opposite.unop U)))
    rw [Category.assoc, hn, ← Category.assoc ((ringCatSheaf (R_X.over Z)).obj.map _),
      ← CategoryTheory.Functor.map_comp, ← op_comp]
    erw [hid, Category.id_comp]
    exact congrArg (fun m => m.hom.app U) (IsIso.hom_inv_id φ₃)
  let Eqmods := SheafOfModules.pushforwardPushforwardEquivalence eSlice φ₃ ψ₃ H₁ H₂
  haveI : Eqmods.inverse.IsEquivalence := Eqmods.isEquivalence_inverse
  have hadj : (SheafOfModules.pushforward.{u + 1} ψ₃).IsRightAdjoint :=
    Functor.isRightAdjoint_of_isEquivalence (F := Eqmods.inverse)
  haveI : (SheafOfModules.pushforward.{u + 1} ψ₃).IsRightAdjoint := hadj
  haveI : Eqmods.functor.IsEquivalence := Eqmods.isEquivalence_functor
  have hadj₃ : (SheafOfModules.pushforward.{u + 1} φ₃).IsRightAdjoint :=
    Functor.isRightAdjoint_of_isEquivalence (F := Eqmods.functor)
  haveI : (SheafOfModules.pushforward.{u + 1} φ₃).IsRightAdjoint := hadj₃
  have hpull₃ : SheafOfModules.pullback.{u + 1} φ₃ ≅ Eqmods.inverse :=
    Adjunction.leftAdjointUniq (SheafOfModules.pullbackPushforwardAdjunction φ₃)
      Eqmods.symm.toAdjunction
  constructor
  · intro hN
    have hIso : (SheafOfModules.pullback.{u + 1} φ₃).obj
        ((normalChartSliceModules hX Z).obj N) ≅ N :=
      (hpull₃.app ((normalChartSliceModules hX Z).obj N)).trans
        (Eqmods.unitIso.app N).symm
    have hQC : ((SheafOfModules.pullback.{u + 1} φ₃).obj
        ((normalChartSliceModules hX Z).obj N)).IsQuasicoherent :=
      CategoryTheory.ObjectProperty.prop_of_iso _ hIso.symm hN
    exact dmEtaleSlice_qcoh_reflects eSlice
      (inferInstanceAs (eSlice.functor.IsContinuous J_Z (J_X.over Z)))
      (inferInstanceAs (eSlice.inverse.IsContinuous (J_X.over Z) J_Z))
      φ₃ inferInstance hadj₃ _ hQC
  · intro hN
    have hpull : SheafOfModules.pullback.{u + 1} ψ₃ ≅ normalChartSliceModules hX Z :=
      Adjunction.leftAdjointUniq (SheafOfModules.pullbackPushforwardAdjunction ψ₃)
        Eqmods.toAdjunction
    have hQCpull : SheafOfModules.isQuasicoherent (ringCatSheaf R_Z)
        ((SheafOfModules.pullback.{u + 1} ψ₃).obj N) :=
      CategoryTheory.ObjectProperty.prop_of_iso _ (hpull.app N).symm hN
    exact HodgeAtoms.Stack.dmEtaleSlice_qcoh_reflects eSlice.symm
      (inferInstanceAs (eSlice.inverse.IsContinuous (J_X.over Z) J_Z))
      (inferInstanceAs (eSlice.functor.IsContinuous J_Z (J_X.over Z)))
      ψ₃ inferInstance hadj N hQCpull

end HodgeAtoms.Stack
