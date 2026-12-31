module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_inverse_functor
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.StandardResolution
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map.algebraicSpaceStackMap_pt_app
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api.alpha_components
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
import StacksFrontier.CategoryTheory.Sites.PushforwardContinuousCalculus
import TauCeti.CategoryTheory.Sites.Over.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Oₑ[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "DMₛ[" W "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W)
local notation "schMap" => HodgeAtoms.Stack.ofPresheafHom

private lemma normalChartSliceStructureIso_inv_unit {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
    (s : globalFunctions Q.V.obj) :
    let unit (Y : SchPseudofunctor.{u}) :=
      @CategoryTheory.toSheafify _ _ (etaleTopology Y) CommRingCat.{u + 1} _
        (Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, u + 1} _)
        (structurePresheaf Y)
    ((normalChartSliceStructureIso hX Z).inv.hom.app (op Q)).hom
        (((unit (ofAlgSpace Z.V).toSchPseudofunctor).app (op Q)).hom s) =
      ((unit X.toSchPseudofunctor).app (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q)))).hom s := by
  intro unit
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
  let : HasWeakSheafify J CommRingCat.{u + 1} :=
    @Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, 0} _ _ J
  let : HasWeakSheafify K CommRingCat.{u + 1} :=
    @Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, 0} _ _ K
  have hY : Presheaf.IsSheaf J (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf X)
  have hC : Presheaf.IsSheaf K (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf (ofAlgSpace Z.V))
  have keyJ : ∀ (A : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (t : (structurePresheaf X.toSchPseudofunctor).obj A),
      (isoSheafify J hY).inv.app A
        ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app A t) = t := by
    intro A t
    have h := congrFun (congrArg (fun f => f.app A)
      (toSheafify_sheafifyLift J (𝟙 (structurePresheaf X.toSchPseudofunctor)) hY)) t
    simpa only [isoSheafify_inv, isoSheafify_hom, NatTrans.comp_app, NatTrans.id_app,
      CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.id_apply] using h
  have keyK : ∀ (A : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
      (t : (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor).obj A),
      (isoSheafify K hC).inv.app A
        ((toSheafify K (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor)).app A t) = t := by
    intro A t
    have h := congrFun (congrArg (fun f => f.app A)
      (toSheafify_sheafifyLift K (𝟙 (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor)) hC)) t
    simpa only [isoSheafify_inv, isoSheafify_hom, NatTrans.comp_app, NatTrans.id_app,
      CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.id_apply] using h
  have keyJ' : ∀ (A : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (x : (structureSheafCommRing X.toSchPseudofunctor).obj.obj A),
      (toSheafify J (structurePresheaf X.toSchPseudofunctor)).app A
        ((isoSheafify J hY).inv.app A x) = x := by
    intro A x
    have h := IsIso.inv_hom_id_apply ((isoSheafify J hY).hom.app A) x
    rw [NatIso.inv_hom_app] at h
    simpa only [isoSheafify_hom] using h
  have hex := normalChartSliceStructureIso_inv_inv_app_apply hX Z hY hC Q
    ((toSheafify K (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor)).app (op Q) s)
  have hex' := hex.trans (keyK (op Q) s)
  have heq : (isoSheafify J hY).inv.app (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q)))
        ((normalChartSliceStructureIso hX Z).inv.hom.app (op Q)
          ((toSheafify K (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor)).app (op Q) s)) =
      (isoSheafify J hY).inv.app (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q)))
        ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app
          (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q))) s) := by
    rw [hex']
    exact (keyJ (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q))) s).symm
  have h1 := (keyJ' (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q)))
    ((normalChartSliceStructureIso hX Z).inv.hom.app (op Q)
      ((toSheafify K (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor)).app (op Q) s))).symm
  have h2 := congrArg ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app
    (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q)))) heq
  have h3 := keyJ' (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q)))
    ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app
      (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q))) s)
  exact h1.trans (h2.trans h3)

private lemma normalChartSliceStructureIso_hom_unit {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
    (s : globalFunctions Q.V.obj) :
    let unit (Y : SchPseudofunctor.{u}) :=
      @CategoryTheory.toSheafify _ _ (etaleTopology Y) CommRingCat.{u + 1} _
        (Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, u + 1} _)
        (structurePresheaf Y)
    ((normalChartSliceStructureIso hX Z).hom.hom.app (op Q)).hom
        (((unit X.toSchPseudofunctor).app (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q)))).hom s) =
      ((unit (ofAlgSpace Z.V).toSchPseudofunctor).app (op Q)).hom s := by
  intro unit
  have hinv := normalChartSliceStructureIso_inv_unit hX Z Q s
  dsimp only at hinv
  rw [← hinv]
  have hAB : (normalChartSliceStructureIso hX Z).inv.hom.app (op Q) ≫
      (normalChartSliceStructureIso hX Z).hom.hom.app (op Q) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← CategoryTheory.ObjectProperty.FullSubcategory.comp_hom,
      Iso.inv_hom_id, CategoryTheory.ObjectProperty.FullSubcategory.id_hom]
    rfl
  exact congrArg (fun f => f.hom (((unit (ofAlgSpace Z.V).toSchPseudofunctor).app (op Q)).hom s)) hAB

set_option backward.isDefEq.respectTransparency false in
private theorem etaleSlicePullback_iso_normalChartSliceModules
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (e : (Over U) ≌ AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
    (canonical : e.functor = sliceForgetFunctor hX U)
    [e.functor.IsContinuous ((etaleTopology X.toSchPseudofunctor).over U)
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)]
    (φ : (ringCatSheaf Oₑ[X]).over U ⟶
      (e.functor.sheafPushforwardContinuous RingCat.{u + 1}
        ((etaleTopology X.toSchPseudofunctor).over U)
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)).obj
        (ringCatSheaf Oₑ[ofAlgSpace U.V]))
    [IsIso φ]
    [(SheafOfModules.pushforward.{u + 1} φ).IsRightAdjoint]
    (hunits : ∀ (D : Over U) (s : globalFunctions D.left.V.obj),
      let unit (Y : SchPseudofunctor.{u}) :=
        @CategoryTheory.toSheafify _ _ (etaleTopology Y) CommRingCat.{u + 1} _
          (Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, u + 1} _)
          (structurePresheaf Y)
      let j : (e.functor.obj D).V ⟶ D.left.V :=
        eqToHom (congrArg (fun F => (Functor.obj F D).V) canonical)
      (φ.hom.app (op D)).hom
        (((unit X.toSchPseudofunctor).app (op D.left)).hom s) =
        ((unit (ofAlgSpace U.V).toSchPseudofunctor).app (op (e.functor.obj D))).hom
          (globalFunctionsMap j.hom s)) :
    Nonempty (SheafOfModules.pullback.{u + 1} φ ≅ normalChartSliceModules hX U) := by
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let U_Z := (ofAlgSpace U.V).toSchPseudofunctor
  let R_Z := structureSheafCommRing U_Z
  let J_X := etaleTopology X.toSchPseudofunctor
  let J_Z := etaleTopology U_Z
  obtain ⟨η, ε, -, hεspec⟩ := sliceSiteInverse hX U
  let eSlice : AlgebraicSpaceEtaleObject U_Z ≌ Over U :=
    CategoryTheory.Equivalence.mk (sliceChartFunctor hX U) (sliceForgetFunctor hX U)
      η.symm ε
  have : (sliceChartFunctor hX U).IsDenseSubsite J_Z (J_X.over U) :=
    sliceChartDense hX U
  have : eSlice.functor.IsContinuous J_Z (J_X.over U) :=
    inferInstanceAs ((sliceChartFunctor hX U).IsContinuous J_Z (J_X.over U))
  have : eSlice.functor.IsCocontinuous J_Z (J_X.over U) :=
    inferInstanceAs ((sliceChartFunctor hX U).IsCocontinuous J_Z (J_X.over U))
  have : eSlice.inverse.IsContinuous (J_X.over U) J_Z :=
    eSlice.toAdjunction.isContinuous_of_isCocontinuous J_Z (J_X.over U)
  let φ₃ : ringCatSheaf R_Z ⟶
      (eSlice.functor.sheafPushforwardContinuous RingCat.{u + 1} J_Z (J_X.over U)).obj
        (ringCatSheaf (R_X.over U)) :=
    (sheafCompose J_Z (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hX U).inv
  have : IsIso φ₃ :=
    Functor.map_isIso (sheafCompose J_Z (forget₂ CommRingCat RingCat.{u + 1}))
      (normalChartSliceStructureIso hX U).inv
  let adj := eSlice.toAdjunction
  let shAdj := adj.sheafPushforwardContinuous (E := RingCat.{u + 1}) J_Z (J_X.over U)
  let ψ₃ : ringCatSheaf (R_X.over U) ⟶
      (eSlice.inverse.sheafPushforwardContinuous RingCat.{u + 1} (J_X.over U) J_Z).obj
        (ringCatSheaf R_Z) :=
    shAdj.unit.app (ringCatSheaf (R_X.over U)) ≫
      (eSlice.inverse.sheafPushforwardContinuous RingCat.{u + 1} (J_X.over U) J_Z).map (inv φ₃)
  have H₁ : Functor.whiskerRight (NatTrans.op eSlice.counit) (ringCatSheaf (R_X.over U)).obj =
      ψ₃.hom ≫ eSlice.inverse.op.whiskerLeft φ₃.hom := by
    ext U' : 2
    simp [ψ₃, shAdj, adj, Adjunction.sheafPushforwardContinuous_unit_app_hom_app]
  have H₂ : φ₃.hom ≫ eSlice.functor.op.whiskerLeft ψ₃.hom ≫
      Functor.whiskerRight (NatTrans.op eSlice.unit) (ringCatSheaf R_Z).obj =
      𝟙 (ringCatSheaf R_Z).obj := by
    ext U' : 2
    have hn : ((inv φ₃).hom.app (op (eSlice.inverse.obj (eSlice.functor.obj (Opposite.unop U'))))) ≫
        (ringCatSheaf R_Z).obj.map (eSlice.unit.app (Opposite.unop U')).op =
        (ringCatSheaf (R_X.over U)).obj.map (eSlice.functor.map (eSlice.unit.app (Opposite.unop U'))).op ≫
          (inv φ₃).hom.app U' :=
      ((inv φ₃).hom.naturality (eSlice.unit.app (Opposite.unop U')).op).symm
    have htri : eSlice.functor.map (eSlice.unit.app (Opposite.unop U')) ≫
        adj.counit.app (eSlice.functor.obj (Opposite.unop U')) = 𝟙 _ :=
      adj.left_triangle_components _
    dsimp only [Functor.id_obj] at htri
    change φ₃.hom.app U' ≫
        ((ringCatSheaf (R_X.over U)).obj.map (adj.counit.app (eSlice.functor.obj (Opposite.unop U'))).op ≫
          (inv φ₃).hom.app (op (eSlice.inverse.obj (eSlice.functor.obj (Opposite.unop U'))))) ≫
        (ringCatSheaf R_Z).obj.map (eSlice.unit.app (Opposite.unop U')).op = 𝟙 _
    have hid : (ringCatSheaf (R_X.over U)).obj.map
        (eSlice.functor.map (eSlice.unit.app (Opposite.unop U')) ≫
          adj.counit.app (eSlice.functor.obj (Opposite.unop U'))).op =
        𝟙 ((ringCatSheaf (R_X.over U)).obj.obj (op (eSlice.functor.obj (Opposite.unop U')))) := by
      rw [htri]
      exact (ringCatSheaf (R_X.over U)).obj.map_id (op (eSlice.functor.obj (Opposite.unop U')))
    rw [Category.assoc, hn, ← Category.assoc ((ringCatSheaf (R_X.over U)).obj.map _),
      ← CategoryTheory.Functor.map_comp, ← op_comp]
    erw [hid, Category.id_comp]
    exact congrArg (fun m => m.hom.app U') (IsIso.hom_inv_id φ₃)
  let eqvMod := SheafOfModules.pushforwardPushforwardEquivalence.{u + 1} eSlice φ₃ ψ₃ H₁ H₂
  let eCanon : e.functor ≅ eSlice.inverse := eqToIso canonical
  have hinv_φ₃ : inv φ₃ = (sheafCompose J_Z (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hX U).hom := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hφeq : ψ₃ ≫ (Functor.sheafPushforwardContinuousNatTrans eCanon.hom RingCat.{u + 1}
      (J_X.over U) J_Z).app (ringCatSheaf R_Z) = φ := by
    let : HasWeakSheafify J_X CommRingCat.{u + 1} :=
      @Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, 0} _ _ J_X
    let : HasWeakSheafify J_Z CommRingCat.{u + 1} :=
      @Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, 0} _ _ J_Z
    have hY : Presheaf.IsSheaf J_X (structurePresheaf X.toSchPseudofunctor) :=
      Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
        (structurePresheaf_isSheaf X)
    have hεhom : ∀ D : Over U, EtaleSiteHom.φ (eSlice.counit.app D).left = 𝟙 D.left.V := by
      intro D
      have hspec := hεspec D
      dsimp only at hspec
      obtain ⟨hinv, -⟩ := hspec
      have h0 : ε.hom.app D ≫ ε.inv.app D = 𝟙 _ :=
        congrArg (fun k => k.app D) ε.hom_inv_id
      have h := congrArg (fun k => EtaleSiteHom.φ k.left) h0
      have hleft : (ε.hom.app D ≫ ε.inv.app D).left =
          (ε.hom.app D).left ≫ (ε.inv.app D).left := rfl
      rw [hleft, EtaleSiteHom.comp_φ, hinv] at h
      change EtaleSiteHom.φ (ε.hom.app D).left ≫ 𝟙 D.left.V = 𝟙 D.left.V at h
      change EtaleSiteHom.φ (ε.hom.app D).left = 𝟙 D.left.V
      simpa using h
    have etale_eqToHom_φ : ∀ {Y : SchPseudofunctor.{u}}
        {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
        {A B : AlgebraicSpaceEtaleObject Y P} (h : A = B),
        (eqToHom h).φ = eqToHom (congrArg (fun V => V.V) h) := by
      rintro Y P A B rfl
      rfl
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext D
    rcases D with ⟨D⟩
    apply ConcreteCategory.hom_ext
    intro x
    let s : globalFunctions D.left.V.obj :=
      (isoSheafify J_X hY).inv.app (op D.left) x
    have hx : x = ((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app
        (op D.left)).hom s := by
      have h := IsIso.inv_hom_id_apply ((isoSheafify J_X hY).hom.app (op D.left)) x
      rw [NatIso.inv_hom_app] at h
      simpa only [isoSheafify_hom] using h.symm
    rw [hx]
    have hRHS := hunits D s
    dsimp only at hRHS
    change (CommRingCat.Hom.hom (R_Z.obj.map (eCanon.hom.app D).op))
      ((RingCat.Hom.hom ((inv φ₃).hom.app (op (eSlice.inverse.obj D))))
        ((CommRingCat.Hom.hom ((R_X.over U).obj.map (eSlice.counit.app D).op))
          (((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app (op D.left)).hom s))) =
      (RingCat.Hom.hom (φ.hom.app (op D)))
        (((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app (op D.left)).hom s)
    rw [hRHS]
    have hnat1 : ((R_X.over U).obj.map (eSlice.counit.app D).op).hom
          (((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app (op D.left)).hom s) =
        ((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app
          (op ((Over.forget U).obj ((sliceChartFunctor hX U).obj (eSlice.inverse.obj D))))).hom s := by
      have h := congrArg (fun k => k.hom
          (show (structurePresheaf X.toSchPseudofunctor).obj (op D.left) from s))
        ((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).naturality
          ((Over.forget U).map (eSlice.counit.app D)).op)
      change ((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app _).hom
          (((structurePresheaf X.toSchPseudofunctor).map
            ((Over.forget U).map (eSlice.counit.app D)).op).hom s) =
        (R_X.obj.map ((Over.forget U).map (eSlice.counit.app D)).op).hom
          (((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app (op D.left)).hom s) at h
      have hmap : ((structurePresheaf X.toSchPseudofunctor).map
          ((Over.forget U).map (eSlice.counit.app D)).op).hom s = s := by
        rw [structurePresheaf_map_hom]
        simp only [Quiver.Hom.unop_op]
        have hφ : EtaleSiteHom.φ ((Over.forget U).map (eSlice.counit.app D)) = 𝟙 D.left.V :=
          hεhom D
        rw [hφ]
        exact globalFunctionsMap_id_apply s
      rw [hmap] at h
      exact h.symm
    change ((R_Z.obj.map (eCanon.hom.app D).op).hom
      (((inv φ₃).hom.app (op (eSlice.inverse.obj D))).hom
        (((R_X.over U).obj.map (eSlice.counit.app D).op).hom
          (((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app (op D.left)).hom s)))) = _
    rw [hnat1, hinv_φ₃]
    have hθ := normalChartSliceStructureIso_hom_unit hX U (eSlice.inverse.obj D) s
    dsimp only at hθ
    change (R_Z.obj.map (eCanon.hom.app D).op).hom
        (((normalChartSliceStructureIso hX U).hom.hom.app (op (eSlice.inverse.obj D))).hom
          (((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app _).hom s)) = _
    erw [hθ]
    have hnat2 := congrArg (fun k => k.hom
        (show (structurePresheaf U_Z).obj (op (eSlice.inverse.obj D)) from s))
      ((toSheafify J_Z (structurePresheaf U_Z)).naturality (eCanon.hom.app D).op)
    change ((toSheafify J_Z (structurePresheaf U_Z)).app (op (e.functor.obj D))).hom
        (((structurePresheaf U_Z).map (eCanon.hom.app D).op).hom s) =
      (R_Z.obj.map (eCanon.hom.app D).op).hom
        (((toSheafify J_Z (structurePresheaf U_Z)).app (op (eSlice.inverse.obj D))).hom s) at hnat2
    rw [← hnat2, structurePresheaf_map_hom]
    simp only [Quiver.Hom.unop_op]
    congr 1
    have hec : (eCanon.hom.app D).φ =
        eqToHom (congrArg (fun F => (F.obj D).V) canonical) := by
      have h1 : eCanon.hom.app D = eqToHom (congrArg (fun F => F.obj D) canonical) := by
        simp [eCanon]
      rw [h1, etale_eqToHom_φ]
    rw [hec]
    rfl
  let ePush : SheafOfModules.pushforward.{u + 1} ψ₃ ≅ SheafOfModules.pushforward.{u + 1} φ :=
    SheafOfModules.pushforwardCongr₂.{u + 1} ψ₃ eCanon hφeq
  exact ⟨Adjunction.leftAdjointUniq
    (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} φ)
    (eqvMod.toAdjunction.ofNatIsoRight ePush)⟩

set_option backward.isDefEq.respectTransparency false in
private noncomputable def normalChartSlice_comp_functor_iso
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {A : Scheme.{u}} (eA : U.V ≅ AlgSpace.ofScheme.obj A) :
    let κ : StackInGroupoids.Hom (schemeStack A) (ofAlgSpace U.V) := schMap eA.inv.hom
    let hκ : IsRepresentableWith (HoldsViaSome @Etale) κ := by
      have hκ_eq : algebraicSpaceStackMap eA.inv = κ :=
        strongTrans_eq_of_pt (fun T x => algebraicSpaceStackMap_pt_app eA.inv T x)
      rw [← hκ_eq]
      exact isRepresentableWithEtale_ofPresheafMap_iso eA.symm
    let hκv : IsRepresentableWith (HoldsViaSome @Etale) (κ.vcomp U.v) :=
      compositionRepresentableEtale κ U.v hκ U.isEtale
    let hUdm := algebraicSpace_isDeligneMumford U.V
    let KA : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj A, κ, hκ⟩
    let UA : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj A, κ.vcomp U.v, hκv⟩
    (sliceChartFunctor hUdm KA ⋙ Over.forget KA) ⋙ (sliceChartFunctor hX U ⋙ Over.forget U) ≅
      (sliceChartFunctor hX UA ⋙ Over.forget UA) := by
  intro κ hκ hκv hUdm KA UA
  let F_A : AlgebraicSpaceEtaleObject (ofAlgSpace KA.V).toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
    sliceChartFunctor hUdm KA ⋙ Over.forget KA
  let F_U : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    sliceChartFunctor hX U ⋙ Over.forget U
  let F₁ := F_A ⋙ F_U
  let F₂ := sliceChartFunctor hX UA ⋙ Over.forget UA
  let eId (Q : AlgebraicSpaceEtaleObject (ofAlgSpace KA.V).toSchPseudofunctor) :
      @Iso ((ofAlgSpace Q.V).toSchPseudofunctor ⟶ (ofAlgSpace Q.V).toSchPseudofunctor) _
        (𝟙 (ofAlgSpace Q.V).toSchPseudofunctor)
        (schMap (𝟙 Q.V.obj)) :=
    eqToIso (strongTrans_id_ofPresheafHom_algSpace (A := Q.V))
  let mkAssocHom (Q : AlgebraicSpaceEtaleObject (ofAlgSpace KA.V).toSchPseudofunctor) :
      F₁.obj Q ⟶ F₂.obj Q :=
    EtaleSiteHom.mk (𝟙 Q.V)
      (Bicategory.associator (B := SchPseudofunctor.{u}) Q.v κ U.v ≪≫
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (Q.v.vcomp (κ.vcomp U.v))).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eId Q)
          (Q.v.vcomp (κ.vcomp U.v)))
  let mkAssocInv (Q : AlgebraicSpaceEtaleObject (ofAlgSpace KA.V).toSchPseudofunctor) :
      F₂.obj Q ⟶ F₁.obj Q :=
    EtaleSiteHom.mk (𝟙 Q.V)
      ((Bicategory.associator (B := SchPseudofunctor.{u}) Q.v κ U.v).symm ≪≫
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) ((Q.v.vcomp κ).vcomp U.v)).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eId Q)
          ((Q.v.vcomp κ).vcomp U.v))
  have hα_hom : ∀ (Q : AlgebraicSpaceEtaleObject (ofAlgSpace KA.V).toSchPseudofunctor)
      (T : Scheme.{u}ᵒᵖ) (x : Q.V.obj.obj T),
      ((mkAssocHom Q).α T x).hom = 𝟙 _ := by
    intro Q T x
    rw [EtaleSiteHom.alpha_hom_app]
    change (((Bicategory.associator (B := SchPseudofunctor.{u}) Q.v κ U.v).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) ≫
      (((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (Q.v.vcomp (κ.vcomp U.v))).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) ≫
      ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eId Q)
        (Q.v.vcomp (κ.vcomp U.v))).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)))) = 𝟙 _
    have h1 : ((Bicategory.associator (B := SchPseudofunctor.{u}) Q.v κ U.v).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) = 𝟙 _ := rfl
    have h2 : ((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (Q.v.vcomp (κ.vcomp U.v))).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) = 𝟙 _ := rfl
    have h3 : ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eId Q)
        (Q.v.vcomp (κ.vcomp U.v))).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) = 𝟙 _ := by
      change (((Q.v.vcomp (κ.vcomp U.v)).app ⟨T⟩).toFunctor.map
        (((eId Q).hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) = 𝟙 _
      have hdisc : (((eId Q).hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) = 𝟙 _ :=
        Subsingleton.elim _ _
      rw [hdisc, CategoryTheory.Functor.map_id]
    rw [h1, h2, h3]
    erw [Category.id_comp, Category.id_comp]
    rfl
  have hα_inv : ∀ (Q : AlgebraicSpaceEtaleObject (ofAlgSpace KA.V).toSchPseudofunctor)
      (T : Scheme.{u}ᵒᵖ) (x : Q.V.obj.obj T),
      ((mkAssocInv Q).α T x).hom = 𝟙 _ := by
    intro Q T x
    rw [EtaleSiteHom.alpha_hom_app]
    change (((Bicategory.associator (B := SchPseudofunctor.{u}) Q.v κ U.v).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) ≫
      (((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) ((Q.v.vcomp κ).vcomp U.v)).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) ≫
      ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eId Q)
        ((Q.v.vcomp κ).vcomp U.v)).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)))) = 𝟙 _
    have h1 : ((Bicategory.associator (B := SchPseudofunctor.{u}) Q.v κ U.v).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) = 𝟙 _ := rfl
    have h2 : ((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) ((Q.v.vcomp κ).vcomp U.v)).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) = 𝟙 _ := rfl
    have h3 : ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eId Q)
        ((Q.v.vcomp κ).vcomp U.v)).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) = 𝟙 _ := by
      change ((((Q.v.vcomp κ).vcomp U.v).app ⟨T⟩).toFunctor.map
        (((eId Q).hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) = 𝟙 _
      have hdisc : (((eId Q).hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) = 𝟙 _ :=
        Subsingleton.elim _ _
      rw [hdisc, CategoryTheory.Functor.map_id]
    rw [h1, h2, h3]
    erw [Category.id_comp, Category.id_comp]
    rfl
  have hα_comp : ∀ {Q₁ Q₂ Q₃ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (f : Q₁ ⟶ Q₂) (g : Q₂ ⟶ Q₃) (T : Scheme.{u}ᵒᵖ) (x : Q₁.V.obj.obj T),
      (EtaleSiteHom.α (f ≫ g) T x).hom = (f.α T x).hom ≫ (g.α T (f.φ.hom.app T x)).hom := by
    intro Q₁ Q₂ Q₃ f g T x
    rw [EtaleSiteHom.alpha_hom_app]
    rfl
  have hα_id : ∀ (Q : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (T : Scheme.{u}ᵒᵖ) (x : Q.V.obj.obj T),
      (EtaleSiteHom.α (𝟙 Q) T x).hom = 𝟙 _ := by
    intro Q T x
    rw [EtaleSiteHom.alpha_hom_app]
    rfl
  have hα_slice : ∀ {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
      (C : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      {W' W : AlgebraicSpaceEtaleObject (ofAlgSpace C.V).toSchPseudofunctor}
      (f : W' ⟶ W) (T : Scheme.{u}ᵒᵖ) (y : W'.V.obj.obj T),
      ((sliceChartMorphism hY C f).α T y).hom = (C.v.app ⟨T⟩).toFunctor.map (f.α T y).hom := by
    intro Y hY C W' W f T y
    rw [EtaleSiteHom.alpha_hom_app]
    rfl
  exact NatIso.ofComponents
    (fun Q =>
      { hom := mkAssocHom Q
        inv := mkAssocInv Q
        hom_inv_id := by
          refine EtaleSiteHom.ext_α ?_ (fun T x => heq_of_eq ?_)
          · rw [EtaleSiteHom.comp_φ]
            exact Category.comp_id (𝟙 Q.V)
          · rw [hα_comp, hα_hom, hα_inv, Category.id_comp, hα_id]
            rfl
        inv_hom_id := by
          refine EtaleSiteHom.ext_α ?_ (fun T x => heq_of_eq ?_)
          · rw [EtaleSiteHom.comp_φ]
            exact Category.comp_id (𝟙 Q.V)
          · rw [hα_comp, hα_inv, hα_hom, Category.id_comp, hα_id]
            rfl })
    (fun {Q R} g => by
      refine EtaleSiteHom.ext_α ?_ (fun T x => heq_of_eq ?_)
      · have hL : (F₁.map g ≫ mkAssocHom R).φ = g.φ :=
          (EtaleSiteHom.comp_φ (F₁.map g) (mkAssocHom R)).trans (Category.comp_id g.φ)
        have hR : (mkAssocHom Q ≫ F₂.map g).φ = g.φ :=
          (EtaleSiteHom.comp_φ (mkAssocHom Q) (F₂.map g)).trans (Category.id_comp g.φ)
        exact hL.trans hR.symm
      · rw [hα_comp, hα_comp, hα_hom, hα_hom, Category.comp_id, Category.id_comp]
        change ((sliceChartMorphism hX U (sliceChartMorphism hUdm KA g)).α T x).hom =
          ((sliceChartMorphism hX UA g).α T x).hom
        rw [hα_slice hX U, hα_slice hUdm KA, hα_slice hX UA]
        rfl)

private lemma normalChartSlice_comp_functor_iso_φ
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {A : Scheme.{u}} (eA : U.V ≅ AlgSpace.ofScheme.obj A)
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace (AlgSpace.ofScheme.obj A)).toSchPseudofunctor) :
    ((normalChartSlice_comp_functor_iso hX U eA).hom.app Q).φ = 𝟙 Q.V := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma normalChartSlice_comp_ring_eq
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {A : Scheme.{u}} (eA : U.V ≅ AlgSpace.ofScheme.obj A) :
    let κ : StackInGroupoids.Hom (schemeStack A) (ofAlgSpace U.V) := schMap eA.inv.hom
    let hκ : IsRepresentableWith (HoldsViaSome @Etale) κ := by
      have hκ_eq : algebraicSpaceStackMap eA.inv = κ :=
        strongTrans_eq_of_pt (fun T x => algebraicSpaceStackMap_pt_app eA.inv T x)
      rw [← hκ_eq]
      exact isRepresentableWithEtale_ofPresheafMap_iso eA.symm
    let hκv : IsRepresentableWith (HoldsViaSome @Etale) (κ.vcomp U.v) :=
      compositionRepresentableEtale κ U.v hκ U.isEtale
    let hUdm := algebraicSpace_isDeligneMumford U.V
    let KA : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj A, κ, hκ⟩
    let UA : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj A, κ.vcomp U.v, hκv⟩
    let J_X := etaleTopology X.toSchPseudofunctor
    let J_U := etaleTopology (ofAlgSpace U.V).toSchPseudofunctor
    let J_A := etaleTopology (ofAlgSpace KA.V).toSchPseudofunctor
    letI : (sliceChartFunctor hX U).IsDenseSubsite J_U (J_X.over U) := sliceChartDense hX U
    letI : (sliceChartFunctor hUdm KA).IsDenseSubsite J_A (J_U.over KA) := sliceChartDense hUdm KA
    letI : (sliceChartFunctor hX UA).IsDenseSubsite J_A (J_X.over UA) := sliceChartDense hX UA
    let F_A := sliceChartFunctor hUdm KA ⋙ Over.forget KA
    let F_U := sliceChartFunctor hX U ⋙ Over.forget U
    let F₁ := F_A ⋙ F_U
    let F₂ := sliceChartFunctor hX UA ⋙ Over.forget UA
    letI : F_A.IsContinuous J_A J_U := Functor.isContinuous_comp _ _ _ (J_U.over KA) _
    letI : F_U.IsContinuous J_U J_X := Functor.isContinuous_comp _ _ _ (J_X.over U) _
    letI : F₁.IsContinuous J_A J_X := Functor.isContinuous_comp _ _ _ J_U _
    letI : F₂.IsContinuous J_A J_X := Functor.isContinuous_comp _ _ _ (J_X.over UA) _
    let RX := ringCatSheaf Oₑ[X]
    let RU := ringCatSheaf Oₑ[ofAlgSpace U.V]
    let RA := ringCatSheaf Oₑ[ofAlgSpace KA.V]
    let ψ_U : RU ⟶ (F_U.sheafPushforwardContinuous RingCat.{u + 1} J_U J_X).obj RX :=
      (sheafCompose J_U (forget₂ CommRingCat RingCat.{u + 1})).map
        (normalChartSliceStructureIso hX U).inv
    let ψ_A : RA ⟶ (F_A.sheafPushforwardContinuous RingCat.{u + 1} J_A J_U).obj RU :=
      (sheafCompose J_A (forget₂ CommRingCat RingCat.{u + 1})).map
        (normalChartSliceStructureIso hUdm KA).inv
    let ψ₁ : RA ⟶ (F₁.sheafPushforwardContinuous RingCat.{u + 1} J_A J_X).obj RX :=
      ψ_A ≫ (F_A.sheafPushforwardContinuous RingCat.{u + 1} J_A J_U).map ψ_U
    let ψ₂ : RA ⟶ (F₂.sheafPushforwardContinuous RingCat.{u + 1} J_A J_X).obj RX :=
      (sheafCompose J_A (forget₂ CommRingCat RingCat.{u + 1})).map
        (normalChartSliceStructureIso hX UA).inv
    ψ₂ ≫ (Functor.sheafPushforwardContinuousNatTrans
      (normalChartSlice_comp_functor_iso hX U eA).hom RingCat.{u + 1} J_A J_X).app RX = ψ₁ := by
  intro κ hκ hκv hUdm KA UA J_X J_U J_A F_A F_U F₁ F₂ RX RU RA ψ_U ψ_A ψ₁ ψ₂
  let α : F₁ ≅ F₂ := normalChartSlice_comp_functor_iso hX U eA
  let : HasWeakSheafify J_A CommRingCat.{u + 1} :=
    @Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, 0} _ _ J_A
  let : HasWeakSheafify J_U CommRingCat.{u + 1} :=
    @Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, 0} _ _ J_U
  let : HasWeakSheafify J_X CommRingCat.{u + 1} :=
    @Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, 0} _ _ J_X
  have hAsheaf : Presheaf.IsSheaf J_A (structurePresheaf (ofAlgSpace KA.V).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf (ofAlgSpace KA.V))
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext Q
  rcases Q with ⟨Q⟩
  apply ConcreteCategory.hom_ext
  intro x
  let s : globalFunctions Q.V.obj :=
    (isoSheafify J_A hAsheaf).inv.app (op Q) x
  have hx : x = ((toSheafify J_A (structurePresheaf (ofAlgSpace KA.V).toSchPseudofunctor)).app (op Q)).hom s := by
    have h := IsIso.inv_hom_id_apply ((isoSheafify J_A hAsheaf).hom.app (op Q)) x
    rw [NatIso.inv_hom_app] at h
    simpa only [isoSheafify_hom] using h.symm
  rw [hx]
  have h1 := normalChartSliceStructureIso_inv_unit hX UA Q s
  have h2 := normalChartSliceStructureIso_inv_unit hUdm KA Q s
  have h3 := normalChartSliceStructureIso_inv_unit hX U (F_A.obj Q) s
  dsimp only at h1 h2 h3
  change (Oₑ[X].obj.map (α.hom.app Q).op).hom
      (((normalChartSliceStructureIso hX UA).inv.hom.app (op Q)).hom
        (((toSheafify J_A (structurePresheaf (ofAlgSpace KA.V).toSchPseudofunctor)).app (op Q)).hom s)) =
    ((normalChartSliceStructureIso hX U).inv.hom.app (op (F_A.obj Q))).hom
      (((normalChartSliceStructureIso hUdm KA).inv.hom.app (op Q)).hom
        (((toSheafify J_A (structurePresheaf (ofAlgSpace KA.V).toSchPseudofunctor)).app (op Q)).hom s))
  rw [h1, h2]
  erw [h3]
  have hnat := congrArg (fun k => k.hom
      (show (structurePresheaf X.toSchPseudofunctor).obj (op (F₂.obj Q)) from s))
    ((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).naturality (α.hom.app Q).op)
  change ((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app (op (F₁.obj Q))).hom
      (((structurePresheaf X.toSchPseudofunctor).map (α.hom.app Q).op).hom s) =
    (Oₑ[X].obj.map (α.hom.app Q).op).hom
      (((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app (op (F₂.obj Q))).hom s) at hnat
  erw [← hnat, structurePresheaf_map_hom]
  simp only [Quiver.Hom.unop_op]
  have hφα : (α.hom.app Q).φ = 𝟙 Q.V :=
    normalChartSlice_comp_functor_iso_φ hX U eA Q
  rw [hφα]
  exact congrArg ((toSheafify J_X (structurePresheaf X.toSchPseudofunctor)).app (op (F₁.obj Q))).hom
    (globalFunctionsMap_id_apply s)

set_option backward.isDefEq.respectTransparency false in
private theorem normalChartSliceModules_comp_iso
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {A : Scheme.{u}} (eA : U.V ≅ AlgSpace.ofScheme.obj A)
    (M : SheafOfModules.{u + 1} (ringCatSheaf Oₑ[X])) :
    let κ : StackInGroupoids.Hom (schemeStack A) (ofAlgSpace U.V) := schMap eA.inv.hom
    let hκ : IsRepresentableWith (HoldsViaSome @Etale) κ := by
      have hκ_eq : algebraicSpaceStackMap eA.inv = κ :=
        strongTrans_eq_of_pt (fun T x => algebraicSpaceStackMap_pt_app eA.inv T x)
      rw [← hκ_eq]
      exact isRepresentableWithEtale_ofPresheafMap_iso eA.symm
    let hκv : IsRepresentableWith (HoldsViaSome @Etale) (κ.vcomp U.v) :=
      compositionRepresentableEtale κ U.v hκ U.isEtale
    let KA : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj A, κ, hκ⟩
    let UA : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj A, κ.vcomp U.v, hκv⟩
    Nonempty ((normalChartSliceModules (algebraicSpace_isDeligneMumford U.V) KA).obj
        (((normalChartSliceModules hX U).obj (M.over U)).over KA) ≅
      (normalChartSliceModules hX UA).obj (M.over UA)) := by
  intro κ hκ hκv KA UA
  let J_X := etaleTopology X.toSchPseudofunctor
  let J_U := etaleTopology (ofAlgSpace U.V).toSchPseudofunctor
  let J_A := etaleTopology (ofAlgSpace KA.V).toSchPseudofunctor
  let hUdm := algebraicSpace_isDeligneMumford U.V
  have : (sliceChartFunctor hX U).IsDenseSubsite J_U (J_X.over U) := sliceChartDense hX U
  have : (sliceChartFunctor hUdm KA).IsDenseSubsite J_A (J_U.over KA) := sliceChartDense hUdm KA
  have : (sliceChartFunctor hX UA).IsDenseSubsite J_A (J_X.over UA) := sliceChartDense hX UA
  let F_A := sliceChartFunctor hUdm KA ⋙ Over.forget KA
  let F_U := sliceChartFunctor hX U ⋙ Over.forget U
  let F₁ := F_A ⋙ F_U
  let F₂ := sliceChartFunctor hX UA ⋙ Over.forget UA
  have : F_A.IsContinuous J_A J_U := Functor.isContinuous_comp _ _ _ (J_U.over KA) _
  have : F_U.IsContinuous J_U J_X := Functor.isContinuous_comp _ _ _ (J_X.over U) _
  have : F₁.IsContinuous J_A J_X := Functor.isContinuous_comp _ _ _ J_U _
  have : F₂.IsContinuous J_A J_X := Functor.isContinuous_comp _ _ _ (J_X.over UA) _
  let RX := ringCatSheaf Oₑ[X]
  let RU := ringCatSheaf Oₑ[ofAlgSpace U.V]
  let RA := ringCatSheaf Oₑ[ofAlgSpace KA.V]
  let ψ_U : RU ⟶ (F_U.sheafPushforwardContinuous RingCat.{u + 1} J_U J_X).obj RX :=
    (sheafCompose J_U (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hX U).inv
  let ψ_A : RA ⟶ (F_A.sheafPushforwardContinuous RingCat.{u + 1} J_A J_U).obj RU :=
    (sheafCompose J_A (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hUdm KA).inv
  let ψ₁ : RA ⟶ (F₁.sheafPushforwardContinuous RingCat.{u + 1} J_A J_X).obj RX :=
    ψ_A ≫ (F_A.sheafPushforwardContinuous RingCat.{u + 1} J_A J_U).map ψ_U
  let ψ₂ : RA ⟶ (F₂.sheafPushforwardContinuous RingCat.{u + 1} J_A J_X).obj RX :=
    (sheafCompose J_A (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hX UA).inv
  let α : F₁ ≅ F₂ := normalChartSlice_comp_functor_iso hX U eA
  have hring : ψ₂ ≫ (Functor.sheafPushforwardContinuousNatTrans α.hom RingCat.{u + 1}
      J_A J_X).app RX = ψ₁ :=
    normalChartSlice_comp_ring_eq hX U eA
  have hval₁ : ((normalChartSliceModules hUdm KA).obj
      (((normalChartSliceModules hX U).obj (M.over U)).over KA)).val =
      ((SheafOfModules.pushforward.{u + 1} ψ₁).obj M).val := by
    rw [normalChartSliceModules_obj_val]
    have hinner : (((normalChartSliceModules hX U).obj (M.over U)).over KA).val =
        (PresheafOfModules.pushforward (F := Over.forget KA) (𝟙 (RU.over KA).obj)).obj
          ((normalChartSliceModules hX U).obj (M.over U)).val := rfl
    rw [hinner, normalChartSliceModules_obj_val]
    rfl
  have hval₂ : ((normalChartSliceModules hX UA).obj (M.over UA)).val =
      ((SheafOfModules.pushforward.{u + 1} ψ₂).obj M).val := by
    rw [normalChartSliceModules_obj_val]
    rfl
  let e : ((SheafOfModules.pushforward.{u + 1} ψ₁).obj M).val ≅
      ((SheafOfModules.pushforward.{u + 1} ψ₂).obj M).val :=
    (SheafOfModules.forget RA).mapIso
      ((SheafOfModules.pushforwardCongr₂.{u + 1} ψ₂ α hring).app M).symm
  exact ⟨(SheafOfModules.fullyFaithfulForget RA).preimageIso
    (eqToIso hval₁ ≪≫ e ≪≫ (eqToIso hval₂).symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a continuous ringed slice equivalence `(e, φ)` satisfying the unit formula on an
étale object `U` represented by a scheme `A`, the slice module pullback `(pullback φ) (M.over U)`
is isomorphic to the ordinary étale module pullback `U.v^* M`. -/
@[blueprint "etale_slice_pullback_module_iso"]
theorem etaleSlicePullback_modulePullback_iso
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {A : Scheme.{u}} (eA : U.V ≅ AlgSpace.ofScheme.obj A)
    (e : (Over U) ≌ AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
    (canonical : e.functor = sliceForgetFunctor hX U)
    [e.functor.IsContinuous ((etaleTopology X.toSchPseudofunctor).over U)
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)]
    (φ : (ringCatSheaf Oₑ[X]).over U ⟶
      (e.functor.sheafPushforwardContinuous RingCat.{u + 1}
        ((etaleTopology X.toSchPseudofunctor).over U)
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)).obj
        (ringCatSheaf Oₑ[ofAlgSpace U.V]))
    [IsIso φ]
    [(SheafOfModules.pushforward.{u + 1} φ).IsRightAdjoint]
    (hunits : ∀ (D : Over U) (s : globalFunctions D.left.V.obj),
      let unit (Y : SchPseudofunctor.{u}) :=
        @CategoryTheory.toSheafify _ _ (etaleTopology Y) CommRingCat.{u + 1} _
          (Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, u + 1} _)
          (structurePresheaf Y)
      let j : (e.functor.obj D).V ⟶ D.left.V :=
        eqToHom (congrArg (fun F => (Functor.obj F D).V) canonical)
      (φ.hom.app (op D)).hom
        (((unit X.toSchPseudofunctor).app (op D.left)).hom s) =
        ((unit (ofAlgSpace U.V).toSchPseudofunctor).app (op (e.functor.obj D))).hom
          (globalFunctionsMap j.hom s))
    (M : SheafOfModules.{u + 1} (ringCatSheaf Oₑ[X])) :
    Nonempty ((SheafOfModules.pullback.{u + 1} φ).obj (M.over U) ≅
      (Sheaf.modulePullback Oₑ[X] Oₑ[ofAlgSpace U.V]
        (inducedEtaleRingedToposMorphism U.v hX (algebraicSpace_isDeligneMumford U.V))).obj M) := by
  obtain ⟨ePull⟩ := etaleSlicePullback_iso_normalChartSliceModules hX U e canonical φ hunits
  let hUdm := algebraicSpace_isDeligneMumford U.V
  let κ : StackInGroupoids.Hom (schemeStack A) (ofAlgSpace U.V) := schMap eA.inv.hom
  let κ' : StackInGroupoids.Hom (ofAlgSpace U.V) (schemeStack A) := schMap eA.hom.hom
  have hκ_eq : algebraicSpaceStackMap eA.inv = κ :=
    strongTrans_eq_of_pt (fun T x => algebraicSpaceStackMap_pt_app eA.inv T x)
  have hκ : IsRepresentableWith (HoldsViaSome @Etale) κ := by
    rw [← hκ_eq]
    exact isRepresentableWithEtale_ofPresheafMap_iso eA.symm
  have hκv : IsRepresentableWith (HoldsViaSome @Etale) (κ.vcomp U.v) :=
    compositionRepresentableEtale κ U.v hκ U.isEtale
  let KA : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj A, κ, hκ⟩
  let UA : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj A, κ.vcomp U.v, hκv⟩
  -- Pull both sides back along `κ : schemeStack A ⟶ ofAlgSpace U.V`.
  obtain ⟨eSliceA⟩ := HodgeAtoms.etaleSchemeChartPullbackSliceIsoGeneral hUdm κ hκ
  obtain ⟨eSliceX⟩ := HodgeAtoms.etaleSchemeChartPullbackSliceIsoGeneral hX (κ.vcomp U.v) hκv
  obtain ⟨eComp⟩ := normalChartSliceModules_comp_iso hX U eA M
  let P_κ := Sheaf.modulePullback Oₑ[ofAlgSpace U.V] Oₑ[schemeStack A]
    (inducedEtaleRingedToposMorphism κ hUdm DMₛ[A])
  let P_κ' := Sheaf.modulePullback Oₑ[schemeStack A] Oₑ[ofAlgSpace U.V]
    (inducedEtaleRingedToposMorphism κ' DMₛ[A] hUdm)
  let N₁ := (SheafOfModules.pullback.{u + 1} φ).obj (M.over U)
  let N₂ := (Sheaf.modulePullback Oₑ[X] Oₑ[ofAlgSpace U.V]
    (inducedEtaleRingedToposMorphism U.v hX hUdm)).obj M
  let onA : P_κ.obj N₁ ≅ P_κ.obj N₂ :=
    P_κ.mapIso (ePull.app (M.over U)) ≪≫
    eSliceA.app ((normalChartSliceModules hX U).obj (M.over U)) ≪≫
    eComp ≪≫
    (eSliceX.app M).symm ≪≫
    (HodgeAtoms.etaleModuleCompIso U.v κ hX hUdm DMₛ[A]).app M
  -- Cancel `P_κ` by applying `P_κ'`.
  have hκCancel : ∀ N : SheafOfModules.{u + 1} (ringCatSheaf Oₑ[ofAlgSpace U.V]),
      P_κ'.obj (P_κ.obj N) ≅ N := fun N => by
    have hκid : κ'.vcomp κ = 𝟙 (ofAlgSpace U.V).toSchPseudofunctor := by
      have hUnderlying : eA.hom.hom ≫ eA.inv.hom = 𝟙 U.V.obj :=
        congrArg (fun q => q.hom) eA.hom_inv_id
      change (schMap eA.hom.hom).vcomp (schMap eA.inv.hom) = _
      rw [← ofPresheafHom_comp_algSpace, hUnderlying]
      exact strongTrans_id_ofPresheafHom_algSpace.symm
    exact ((HodgeAtoms.etaleModuleCompIso κ κ' hUdm DMₛ[A] hUdm).app N).symm ≪≫
      (CategoryTheory.Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso hUdm hUdm (eqToIso hκid))).app N ≪≫
      (HodgeAtoms.etaleModuleIdIso (ofAlgSpace U.V) hUdm).app N
  exact ⟨(hκCancel N₁).symm ≪≫ P_κ'.mapIso onA ≪≫ hκCancel N₂⟩

end HodgeAtoms.Stack
