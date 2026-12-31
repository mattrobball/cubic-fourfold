module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.section_map_comparison.etale_zariski_pullback_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.pullback_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback_ext
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.api

/-!
# Compatibility of Zariski chart pullback models along scheme morphisms
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "εP" X:arg => etaleZariskiRingedToposMorphism X

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

/-- The underlying direct-image identification does not change the section before
applying a sheaf morphism on the Zariski site. -/
theorem chartMateSection_underlying (P : Scheme.{u})
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P))) (W : P.Opens)
    (x : (schemeEtaleZariskiModulePresheaf P A).obj (op W)) :
    let D := eqToIso (Sheaf.moduleDirectImage_comp_underlying (εP P))
    let W' := op ((AsSmall.equiv : P.Opens ≌ AsSmall.{u+1} P.Opens).functor.obj W)
    ((D.app A).hom).hom.app W' x = x := by
  intro D W'
  have hh := directImage_underlying_app (εP P) _ A (𝟙 _) (W := W'.unop) x
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hh
  exact hh

/-- The three forgetful comparisons in the chart condition act by transport. -/
theorem chartMateSection_cancel {U P : Scheme.{u}} (i : U ⟶ P)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (mate : A ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism
      (schemeStackMap i) (SDM P) (SDM U))).obj B)
    (W : P.Opens) (x : (schemeEtaleZariskiModulePresheaf P A).obj (op W)) :
  let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
  let epsilonP := etaleZariskiRingedToposMorphism P
  let εU := etaleZariskiRingedToposMorphism U
  let rZ := zariskiLiftedRingedToposMorphism.{u,u+1} i
  let D := eqToIso (Sheaf.moduleDirectImage_comp_underlying g)
  let DP := eqToIso (Sheaf.moduleDirectImage_comp_underlying epsilonP)
  let DU := eqToIso (Sheaf.moduleDirectImage_comp_underlying εU)
  let J := etaleTopology (schemeStack U).toSchPseudofunctor
  let I := etaleTopology (schemeStack P).toSchPseudofunctor
  let flatP := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
    sheafCompose I (forget AddCommGrpCat.{u+1})
  let flatU := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
    sheafCompose J (forget AddCommGrpCat.{u+1})
  let topologySquareComparison := (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta
  let opens : P.Opens ≌ AsSmall.{u+1} P.Opens := AsSmall.equiv
  let W' := op (opens.functor.obj W)
  let s₁ := (epsilonP.geometric.R.map (flatP.map mate)).hom.app W' ((DP.app A).hom.hom.app W' x)
  let s₂ := (epsilonP.geometric.R.map (D.hom.app B)).hom.app W' s₁
  let s₃ := (topologySquareComparison.inv.app (flatU.obj B)).hom.app W' s₂
  let s₄ := (rZ.geometric.R.map (DU.inv.app B)).hom.app W' s₃
  (show (schemeEtaleZariskiModulePresheaf U B).obj (op ((Opens.map i.base).obj W)) from s₄) = chartMateSection i mate W x := by
  apply eq_of_heq
  dsimp only
  have hstep_DU : ∀ {C₁ C₃ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₃]
      {J₁ : GrothendieckTopology C₁} {J₃ : GrothendieckTopology C₃}
      (R₂ : Sheaf J₃ (Type (u + 1)) ⥤ Sheaf J₁ (Type (u + 1)))
      {M₃ : Type (u + 2)} [Category.{u + 1} M₃]
      {F₃ G₃ : M₃ ⥤ Sheaf J₃ (Type (u + 1))} (e₃ : F₃ = G₃) (C₀ : M₃)
      (W' : C₁ᵒᵖ) (z : (R₂.obj (G₃.obj C₀)).obj.obj W'),
      HEq ((R₂.map ((eqToIso e₃).inv.app C₀)).hom.app W' z) z := by
    intro _ _ _ _ _ _ R₂ _ _ F₃ G₃ e₃ C₀ W' z
    subst e₃
    rw [eqToIso_refl, Iso.refl_inv, NatTrans.id_app, R₂.map_id]
    exact HEq.rfl
  have hstep_D : ∀ {C₁ C₂ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
      {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
      (R₁ : Sheaf J₂ (Type (u + 1)) ⥤ Sheaf J₁ (Type (u + 1)))
      {M₂ : Type (u + 2)} [Category.{u + 1} M₂]
      {F₂ G₂ : M₂ ⥤ Sheaf J₂ (Type (u + 1))} (e₂ : F₂ = G₂) (B₀ : M₂)
      {Y : Sheaf J₁ (Type (u + 1))} (β : R₁.obj (G₂.obj B₀) ⟶ Y)
      (W' : C₁ᵒᵖ) (z : (R₁.obj (F₂.obj B₀)).obj.obj W')
      (z' : (R₁.obj (G₂.obj B₀)).obj.obj W'),
      HEq z z' →
      β.hom.app W' ((R₁.map ((eqToIso e₂).hom.app B₀)).hom.app W' z) = β.hom.app W' z' := by
    intro _ _ _ _ _ _ R₁ _ _ F₂ G₂ e₂ B₀ Y β W' z z' hz
    subst e₂
    obtain rfl := eq_of_heq hz
    rw [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, R₁.map_id]
    rfl
  refine (hstep_DU _ _ _ _ _).trans ?_
  let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
  let W' := op ((AsSmall.equiv : P.Opens ≌ AsSmall.{u+1} P.Opens).functor.obj W)
  let flatP := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
    sheafCompose _ (forget AddCommGrpCat.{u+1})
  let flatU := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
    sheafCompose _ (forget AddCommGrpCat.{u+1})
  let β := (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta.inv.app (flatU.obj B)
  let f := (εP P).geometric.R.map (flatP.map mate)
  refine heq_of_eq ((hstep_D (εP P).geometric.R (Sheaf.moduleDirectImage_comp_underlying g)
    B β W' _ (f.hom.app W' x) ?_).trans (chartMateSection_def i mate W x).symm)
  exact heq_of_eq (congrArg (fun z => f.hom.app W' z) (chartMateSection_underlying P A W x))

set_option backward.isDefEq.respectTransparency true in
/-- `isChartModulePullbackMap` says that `rU` carries `i.pullbackSections` to `chartMateSection`
of the étale adjunction mate. -/
theorem isChartModulePullbackMap_apply {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (m : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj A ⟶ B)
    (hm : isChartModulePullbackMap i N A B rP rU m)
    (W : P.Opens) (s : Γ(N, W)) :
    rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections N W s)) =
      chartMateSection i
        ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).homEquiv A B m)
        W (rP.hom.app (op W) (ULift.up s)) := by
  rw [Scheme.Hom.pullbackSections_apply]
  exact chartPullback_mate_section i N A B rP rU m hm W s

/-- Two Zariski chart pullback models connected by a coherent étale pullback comparison
agree on `bigSectionsRestrict` over the global open `⊤`. -/
theorem chartPullbackModels_compat {V U Z : Scheme.{u}} (h : V ⟶ U) (gU : U ⟶ Z)
    (N : Z.Modules)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))
    (MU : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing V)))
    (modelZ : uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf Z A)
    (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback gU).obj N).val ≅ schemeEtaleZariskiModulePresheaf U MU)
    (rV : uliftModulePresheaf.{u + 1} V.ringCatSheaf.obj
        ((Scheme.Modules.pullback (h ≫ gU)).obj N).val ≅ schemeEtaleZariskiModulePresheaf V MV)
    (cU : (Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap gU) (SDM Z) (SDM U))).obj A ⟶ MU)
    (cV : (Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap (h ≫ gU)) (SDM Z) (SDM V))).obj A ⟶ MV)
    (Φ : (Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).obj MU ⟶ MV)
    (hcU : isChartModulePullbackMap gU N A MU modelZ rU cU)
    (hcV : isChartModulePullbackMap (h ≫ gU) N A MV modelZ rV cV)
    (hcompat : cV =
      (Sheaf.modulePullbackTwoIso.{u + 1}
        ((etaleRingedToposTwoCellIso (SDM Z) (SDM V) (eqToIso (schemeStackMap_comp_eq h gU))).trans
          (etaleRingedToposCompositionIso (schemeStackMap gU) (schemeStackMap h)
            (SDM Z) (SDM U) (SDM V)))).hom.app A ≫
      (Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism (schemeStackMap gU) (SDM Z) (SDM U))
        (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).hom.app A ≫
      (Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).map cU ≫ Φ)
    (x : Γ((Scheme.Modules.pullback gU).obj N, ⊤)) :
    rV.hom.app (op ⊤) (ULift.up (Scheme.Modules.bigSectionsRestrict N
        (Over.homMk (U := Over.mk (h ≫ gU)) (V := Over.mk gU) h rfl) x)) =
      chartMateSection h
        ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).homEquiv MU MV Φ)
        ⊤ (rU.hom.app (op ⊤) (ULift.up x)) := by
  let mU := (Sheaf.modulePullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap gU) (SDM Z) (SDM U))).homEquiv A MU cU
  let mV := (Sheaf.modulePullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap (h ≫ gU)) (SDM Z) (SDM V))).homEquiv A MV cV
  let mΦ := (Sheaf.modulePullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).homEquiv MU MV Φ
  have hmate : mV = mateComposite
      (inducedEtaleRingedToposMorphism (schemeStackMap gU) (SDM Z) (SDM U))
      (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))
      (inducedEtaleRingedToposMorphism (schemeStackMap (h ≫ gU)) (SDM Z) (SDM V))
      ((etaleRingedToposTwoCellIso (SDM Z) (SDM V) (eqToIso (schemeStackMap_comp_eq h gU))).trans
        (etaleRingedToposCompositionIso (schemeStackMap gU) (schemeStackMap h)
          (SDM Z) (SDM U) (SDM V))) mU mΦ := by
    rw [mateComposite_def]
    exact modulePullback_homEquiv_comp _ _ _ _ cU Φ cV hcompat
  obtain ⟨e, he, _⟩ := etaleZariskiPullbackHom h MU MV
    ((Scheme.Modules.pullback gU).obj N) ((Scheme.Modules.pullback (h ≫ gU)).obj N)
    rU rV _ (schemeEtaleZariskiRingedSquare h).choose mΦ
  let rhsMod := (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ e
  let lhsMod : (Scheme.Modules.pullback gU).obj N ⟶
      (Scheme.Modules.pushforward h).obj ((Scheme.Modules.pullback (h ≫ gU)).obj N) :=
    (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _
      ((Scheme.Modules.pullbackComp h gU).hom.app N)
  let lhs : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback gU).obj N).val ⟶
      uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
        ((Scheme.Modules.pushforward h).obj ((Scheme.Modules.pullback (h ≫ gU)).obj N)).val :=
    PresheafOfModules.homMk
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map lhsMod.val)
        AddCommGrpCat.uliftFunctor.{u + 1, u})
      (fun W r y => congrArg ULift.up ((lhsMod.val.app W).hom.map_smul r y.down))
  let rhs : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback gU).obj N).val ⟶
      uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
        ((Scheme.Modules.pushforward h).obj ((Scheme.Modules.pullback (h ≫ gU)).obj N)).val :=
    PresheafOfModules.homMk
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map rhsMod.val)
        AddCommGrpCat.uliftFunctor.{u + 1, u})
      (fun W r y => congrArg ULift.up ((rhsMod.val.app W).hom.map_smul r y.down))
  have hφ : ∀ (W : U.Opens) (y : Γ((Scheme.Modules.pullback gU).obj N, W)),
      rV.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (rhs.app (op W) (ULift.up y)).down) =
        chartMateSection h mΦ W (rU.hom.app (op W) (ULift.up y)) := by
    intro W y
    let t := chartMateSection h mΦ W (rU.hom.app (op W) (ULift.up y))
    have ht : ULift.up (rhsMod.app W y) = rV.inv.app (op (h ⁻¹ᵁ W)) t := by
      unfold t
      rw [chartMateSection_def]
      exact he W y
    exact (congrArg (rV.hom.app (op (h ⁻¹ᵁ W))) ht).trans
      (congrArg (fun k => k.app (op (h ⁻¹ᵁ W)) t) rV.inv_hom_id)
  have hfg : lhs = rhs := by
    apply chartPullbackModel_ext gU N
      ((Scheme.Modules.pushforward h).obj ((Scheme.Modules.pullback (h ≫ gU)).obj N))
    intro W0 y
    have hL : lhs.app (op (gU ⁻¹ᵁ W0)) (ULift.up (gU.pullbackSections N W0 y)) =
        ULift.up ((h ≫ gU).pullbackSections N W0 y) := by
      change ULift.up (lhsMod.app (gU ⁻¹ᵁ W0) (gU.pullbackSections N W0 y)) = _
      rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
      rw [← Scheme.Hom.pullbackSections_comp gU N W0 h y]
      have hinv := congrArg (fun k : (Scheme.Modules.pullback (h ≫ gU)).obj N ⟶
          (Scheme.Modules.pullback (h ≫ gU)).obj N =>
          k.app ((h ≫ gU) ⁻¹ᵁ W0) ((h ≫ gU).pullbackSections N W0 y))
        ((Scheme.Modules.pullbackComp h gU).inv_hom_id_app N)
      exact congrArg ULift.up hinv
    have hR : rV.hom.app (op ((h ≫ gU) ⁻¹ᵁ W0))
        (ULift.up (rhs.app (op (gU ⁻¹ᵁ W0)) (ULift.up (gU.pullbackSections N W0 y))).down) =
        rV.hom.app (op ((h ≫ gU) ⁻¹ᵁ W0)) (ULift.up ((h ≫ gU).pullbackSections N W0 y)) := by
      refine (hφ (gU ⁻¹ᵁ W0) (gU.pullbackSections N W0 y)).trans ?_
      rw [isChartModulePullbackMap_apply gU N A MU modelZ rU cU hcU W0 y]
      rw [chartMateSection_comp gU h A MU MV mU mΦ mV hmate W0]
      exact (isChartModulePullbackMap_apply (h ≫ gU) N A MV modelZ rV cV hcV W0 y).symm
    have hRL : rV.hom.app (op ((h ≫ gU) ⁻¹ᵁ W0))
        (ULift.up (rhs.app (op (gU ⁻¹ᵁ W0)) (ULift.up (gU.pullbackSections N W0 y))).down) =
        rV.hom.app (op ((h ≫ gU) ⁻¹ᵁ W0))
          (ULift.up (lhs.app (op (gU ⁻¹ᵁ W0)) (ULift.up (gU.pullbackSections N W0 y))).down) := by
      rw [hL]
      exact hR
    have hcancel := congrArg (rV.inv.app (op ((h ≫ gU) ⁻¹ᵁ W0))) hRL
    have hinv1 := congrArg (fun k => k.app (op ((h ≫ gU) ⁻¹ᵁ W0))
      (ULift.up (rhs.app (op (gU ⁻¹ᵁ W0)) (ULift.up (gU.pullbackSections N W0 y))).down))
      rV.hom_inv_id
    have hinv2 := congrArg (fun k => k.app (op ((h ≫ gU) ⁻¹ᵁ W0))
      (ULift.up (lhs.app (op (gU ⁻¹ᵁ W0)) (ULift.up (gU.pullbackSections N W0 y))).down))
      rV.hom_inv_id
    exact (hinv2.symm.trans (hcancel.symm.trans hinv1))
  have htop := congrArg (fun k => rV.hom.app (op ⊤) (ULift.up (k.app (op ⊤) (ULift.up x)).down)) hfg
  refine Eq.trans ?_ (htop.trans (hφ ⊤ x))
  congr 2
  rw [Scheme.Modules.bigSectionsRestrict_apply]
  change ((Scheme.Modules.pullbackComp h gU).hom.app N ≫
      (Scheme.Modules.pullbackCongr rfl).hom.app N).app ⊤
      (h.pullbackSections ((Scheme.Modules.pullback gU).obj N) ⊤ x) =
    lhsMod.app ⊤ x
  rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
  simp [Scheme.Modules.pullbackCongr]

end HodgeAtoms.Stack
