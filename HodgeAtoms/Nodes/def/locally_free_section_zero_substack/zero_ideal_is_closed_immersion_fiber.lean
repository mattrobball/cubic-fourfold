module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_res
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.scheme_vanishing_representation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_has_finite_local_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_coherence
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_isSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.finite_locally_free_etale_zariski_value_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_direct_image_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.zariski_finite_locally_free_of_etale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_pullback_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift.api
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalTypesToposPullback
import StacksFrontier.RingTheory.LocalCohomology.LocalizedIdealPowerTower

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem full_adjunction_section_lift
    {C₀ C D : Type*} [Category C₀] [Category C] [Category D]
    {I : C₀ ⥤ C} (hI : I.Full)
    {L : C ⥤ D} {R : D ⥤ C} {adj : L ⊣ R}
    {A₀ B₀ : C₀} {X Y : D}
    (hB : IsIso (adj.unit.app (I.obj B₀)))
    (hY : IsIso (adj.counit.app Y))
    (e_dir : I.obj B₀ ≅ R.obj Y)
    (e₀ : L.obj (I.obj A₀) ≅ X)
    (f : X ⟶ Y) :
    ∃ (σ : A₀ ⟶ B₀) (e₁ : L.obj (I.obj B₀) ≅ Y),
      L.map (I.map σ) = e₀.hom ≫ f ≫ e₁.inv := by
  let cY : L.obj (R.obj Y) ≅ Y := @asIso _ _ _ _ (adj.counit.app Y) hY
  let e₁ : L.obj (I.obj B₀) ≅ Y := L.mapIso e_dir ≪≫ cY
  let uB : I.obj B₀ ≅ R.obj (L.obj (I.obj B₀)) := @asIso _ _ _ _ (adj.unit.app (I.obj B₀)) hB
  let ψ : L.obj (I.obj A₀) ⟶ L.obj (I.obj B₀) := e₀.hom ≫ f ≫ e₁.inv
  let ψ₀ : I.obj A₀ ⟶ I.obj B₀ := adj.unit.app (I.obj A₀) ≫ R.map ψ ≫ uB.inv
  have hψ₀ : L.map ψ₀ = ψ := by
    apply (adj.homEquiv (I.obj A₀) (L.obj (I.obj B₀))).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    have hnat := adj.unit.naturality ψ₀
    dsimp only [Functor.id_map, Functor.comp_map] at hnat
    rw [← hnat]
    change (adj.unit.app (I.obj A₀) ≫ R.map ψ ≫ uB.inv) ≫ uB.hom = _
    rw [Category.assoc, Category.assoc, uB.inv_hom_id, Category.comp_id]
  obtain ⟨σ, hσ⟩ := hI.map_surjective ψ₀
  exact ⟨σ, e₁, by rw [hσ, hψ₀]⟩

private theorem nativeZariskiModuleLift_map_zero (U : Scheme.{u}) {A B : U.Modules} :
    (SchemeEtaleZariski.nativeZariskiModuleLift U).map (0 : A ⟶ B) = 0 := by
  have hpre : (SchemeEtaleZariski.nativeZariskiPresheafLift U).map (0 : A ⟶ B) = 0 := by
    ext V m
    exact ULift.ext rfl
  have : ((PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf
        (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} U).1).obj))).IsLeftAdjoint :=
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf
        (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} U).1).obj)).isLeftAdjoint
  show (PresheafOfModules.sheafification (𝟙 _)).map
      ((SchemeEtaleZariski.nativeZariskiPresheafLift U).map (0 : A ⟶ B)) = 0
  rw [hpre]
  exact Functor.map_zero _ _ _

private theorem nativeZariskiModuleLift_unitIso (T : Scheme.{u}) :
    Nonempty ((SchemeEtaleZariski.nativeZariskiModuleLift T).obj
        (SheafOfModules.unit T.ringCatSheaf) ≅
      SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) := by
  let R_ZT := TauCeti.SheafOfModules.ringCatSheaf
    (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let e_unit_pre : (SchemeEtaleZariski.nativeZariskiPresheafLift T).obj
      (SheafOfModules.unit T.ringCatSheaf) ≅ (SheafOfModules.unit R_ZT).val := by
    refine PresheafOfModules.isoMk (fun U => ?_) (fun {U V} i => ?_)
    · exact
        { hom := ModuleCat.ofHom
            (X := ((SchemeEtaleZariski.nativeZariskiPresheafLift T).obj
              (SheafOfModules.unit T.ringCatSheaf)).obj U)
            (Y := (SheafOfModules.unit R_ZT).val.obj U)
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          inv := ModuleCat.ofHom
            (X := (SheafOfModules.unit R_ZT).val.obj U)
            (Y := ((SchemeEtaleZariski.nativeZariskiPresheafLift T).obj
              (SheafOfModules.unit T.ringCatSheaf)).obj U)
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          hom_inv_id := by ext; rfl
          inv_hom_id := by ext; rfl }
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl
  exact ⟨eqToIso (SchemeEtaleZariski.nativeZariskiModuleLift_obj T
      (SheafOfModules.unit T.ringCatSheaf)) ≪≫
    (PresheafOfModules.sheafification (𝟙 _)).mapIso e_unit_pre ≪≫
    TauCeti.SheafOfModules.sheafificationIso _ (SheafOfModules.unit R_ZT)⟩

private theorem zariskiPullback_eq_zero_iff_etalePullback
    {T S : Scheme.{u}} (f : S ⟶ T) {A_T M_T : T.Modules}
    (hMT_lift_qc : SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
      ((SchemeEtaleZariski.nativeZariskiModuleLift T).obj M_T))
    (σ_T : A_T ⟶ M_T) :
    (Scheme.Modules.pullback f).map σ_T = 0 ↔
      (Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).map
        ((Sheaf.modulePullback.{u + 1}
          (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism T)).map
          ((SchemeEtaleZariski.nativeZariskiModuleLift T).map σ_T)) = 0 := by
  let fZ := SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} f
  let fE := inducedEtaleRingedToposMorphism (schemeStackMap f)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
  let ε_T := SchemeEtaleZariski.etaleZariskiRingedToposMorphism T
  let ε_S := SchemeEtaleZariski.etaleZariskiRingedToposMorphism S
  let π_T := Sheaf.modulePullback.{u + 1}
    (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor) ε_T
  let π_S := Sheaf.modulePullback.{u + 1}
    (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} S).1
    (structureSheafCommRing (schemeStack S).toSchPseudofunctor) ε_S
  let adj_S := Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
    (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} S).1
    (structureSheafCommRing (schemeStack S).toSchPseudofunctor) ε_S
  let R_ZS := TauCeti.SheafOfModules.ringCatSheaf
    (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  have hPB_qc : SheafOfModules.isQuasicoherent R_ZS
      ((SchemeEtaleZariski.nativeZariskiModuleLift S).obj
        ((Scheme.Modules.pullback f).obj M_T)) :=
    (SheafOfModules.isQuasicoherent R_ZS).prop_of_iso
      ((asIso (nativeZariskiLift_pullback f)).app M_T)
      (SchemeEtaleZariski.zariskiLiftedPullback_isQuasicoherent f hMT_lift_qc)
  let uM : (SchemeEtaleZariski.nativeZariskiModuleLift S).obj
      ((Scheme.Modules.pullback f).obj M_T) ≅
    (Sheaf.moduleDirectImage ε_S).obj (π_S.obj
      ((SchemeEtaleZariski.nativeZariskiModuleLift S).obj
        ((Scheme.Modules.pullback f).obj M_T))) :=
    @asIso _ _ _ _
      (adj_S.unit.app ((SchemeEtaleZariski.nativeZariskiModuleLift S).obj
        ((Scheme.Modules.pullback f).obj M_T)))
      ((SchemeEtaleZariski.etaleZariskiQcEquivalenceData S).1 _ hPB_qc)
  have : π_S.IsLeftAdjoint := adj_S.isLeftAdjoint
  have : (Sheaf.moduleDirectImage ε_S).IsRightAdjoint := adj_S.isRightAdjoint
  have : (SchemeEtaleZariski.nativeZariskiModuleLift S).Faithful :=
    (SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful S).2
  have hFaith : (Scheme.Modules.pullback f).map σ_T = 0 ↔
      π_S.map ((SchemeEtaleZariski.nativeZariskiModuleLift S).map
        ((Scheme.Modules.pullback f).map σ_T)) = 0 := by
    constructor
    · intro h
      rw [h, nativeZariskiModuleLift_map_zero S, Functor.map_zero]
    · intro h
      have hnat := adj_S.unit.naturality
        ((SchemeEtaleZariski.nativeZariskiModuleLift S).map
          ((Scheme.Modules.pullback f).map σ_T))
      dsimp only [Functor.id_map, Functor.comp_map] at hnat
      have h1 : (Sheaf.moduleDirectImage ε_S).map
          (π_S.map ((SchemeEtaleZariski.nativeZariskiModuleLift S).map
            ((Scheme.Modules.pullback f).map σ_T))) = 0 := by
        rw [h]
        exact Functor.map_zero _ _ _
      have h2 : (SchemeEtaleZariski.nativeZariskiModuleLift S).map
            ((Scheme.Modules.pullback f).map σ_T) ≫ uM.hom = 0 :=
        hnat.trans ((congrArg (adj_S.unit.app _ ≫ ·) h1).trans Limits.comp_zero)
      have hzero : (SchemeEtaleZariski.nativeZariskiModuleLift S).map
          ((Scheme.Modules.pullback f).map σ_T) = 0 := by
        calc (SchemeEtaleZariski.nativeZariskiModuleLift S).map
              ((Scheme.Modules.pullback f).map σ_T)
            = ((SchemeEtaleZariski.nativeZariskiModuleLift S).map
                ((Scheme.Modules.pullback f).map σ_T) ≫ uM.hom) ≫ uM.inv := by
              rw [Category.assoc, uM.hom_inv_id, Category.comp_id]
          _ = 0 ≫ uM.inv := congrArg (· ≫ uM.inv) h2
          _ = 0 := Limits.zero_comp
      exact (SchemeEtaleZariski.nativeZariskiModuleLift S).map_injective
        (hzero.trans (nativeZariskiModuleLift_map_zero S).symm)
  let sq := (SchemeEtaleZariski.schemeEtaleZariskiRingedSquare f).choose
  let sqIso :=
    (Sheaf.modulePullbackCompIso.{u + 1} fZ ε_S).symm ≪≫
      Sheaf.modulePullbackTwoIso.{u + 1} sq ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} ε_T fE
  let α :=
    Functor.isoWhiskerRight (asIso (nativeZariskiLift_pullback f)).symm π_S ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (SchemeEtaleZariski.nativeZariskiModuleLift T) sqIso
  exact hFaith.trans (Stacks.LocalCohomology.natIso_map_eq_zero_iff α σ_T)

private theorem etalePullback_comp_zero_iff
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {M N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : M ⟶ N)
    {T S : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (f : S ⟶ T) :
    let x_T : X.toSchPseudofunctor.CoGrothendieck :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))⟩
    let x_S : X.toSchPseudofunctor.CoGrothendieck :=
      ⟨S, (t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f))⟩
    (Sheaf.modulePullback
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap f)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).map
      ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x_T) hX
          (schemeStack_isDeligneMumford T))).map q) = 0 ↔
    (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (projectiveBundlePoint x_S) hX
        (schemeStack_isDeligneMumford S))).map q = 0 := by
  dsimp only
  let x_T : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨T, (t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))⟩
  let x_S : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨S, (t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f))⟩
  let t₀ : StackInGroupoids.Hom (schemeStack T) X := projectiveBundlePoint x_T
  let t_et := inducedEtaleRingedToposMorphism t₀ hX (schemeStack_isDeligneMumford T)
  let r_S := inducedEtaleRingedToposMorphism (projectiveBundlePoint x_S)
    hX (schemeStack_isDeligneMumford S)
  let fE := inducedEtaleRingedToposMorphism (schemeStackMap f)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
  let a : x_S ⟶ x_T :=
    { base := f
      fiber := (t.app ⟨op S⟩).toFunctor.map
          (eqToHom (congrArg (fun g => ULift.up (Discrete.mk g)) (Category.comp_id f).symm)) ≫
        (t.naturality f.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))) }
  obtain ⟨d, -⟩ := projectiveBundlePointIso_exists a
  let e_2 := (etaleRingedToposCoherence.2.2 hX (schemeStack_isDeligneMumford S) d).choose
  let c_2 := etaleRingedToposCompositionIso t₀ (schemeStackMap f) hX
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
  let compare :=
    Sheaf.modulePullbackTwoIso.{u + 1} (e_2.trans c_2) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} t_et fE
  have hnat := compare.hom.naturality q
  dsimp only [Functor.comp_map] at hnat
  constructor
  · intro h
    apply (cancel_mono (compare.hom.app N)).mp
    rw [hnat, h, Limits.comp_zero, Limits.zero_comp]
  · intro h
    apply (cancel_epi (compare.hom.app M)).mp
    rw [← hnat, h, Limits.zero_comp, Limits.comp_zero]

@[blueprint "_private.HodgeAtoms.Nodes.def.locally_free_section_zero_substack.zero_ideal_is_closed_immersion_fiber.0.HodgeAtoms.Stack.etalePullback_section_zero_iff_imageDual_zero"]
theorem etalePullback_section_zero_iff_imageDual_zero
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F)
    (S : Scheme.{u}) (u : StackInGroupoids.Hom (schemeStack S) X) :
    let R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let sDual : SheafOfModules.dual.{u + 1} F ⟶ SheafOfModules.unit.{u + 1} R :=
      (MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R)) ≫
        (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1} R)).hom
    let L_S := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford S))
    L_S.map s = 0 ↔ L_S.map (Abelian.image.ι sDual) = 0 := by
  dsimp only
  let R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let sDual : SheafOfModules.dual.{u + 1} F ⟶ SheafOfModules.unit.{u + 1} R :=
    (MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R)) ≫
      (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1} R)).hom
  let r_S := inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford S)
  let L_S := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack S).toSchPseudofunctor) r_S
  let : L_S.Monoidal := Sheaf.modulePullbackMonoidal.{u + 1} _ _ r_S
  have : IsIso (TauCeti.dualTensorIhom F) :=
    HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree
      (structureSheafCommRing X.toSchPseudofunctor) F hF
  obtain ⟨hldF⟩ := (TauCeti.nonempty_hasLeftDual_iff_isIso_dualTensorIhom_app (Y := F)).mpr
    inferInstance
  let : HasLeftDual F := hldF
  let : HasLeftDual (L_S.obj F) := L_S.mapHasLeftDual F
  have : IsIso (L_S.ihomComparison F) :=
    Functor.ihomComparison_isIso_of_exactPairing L_S (ᘁF) F
  have : IsIso (L_S.ihomComparison (𝟙_ (SheafOfModules.{u + 1} R))) :=
    Functor.ihomComparison_unit_isIso L_S
  have : IsIso (TauCeti.doubleDualMap (L_S.obj F)) := TauCeti.isIso_doubleDualMap
  have hpre_iff : L_S.map s = 0 ↔
      L_S.map ((MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R))) = 0 := by
    have hzero {A B : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack S).toSchPseudofunctor))} :
        (MonoidalClosed.pre (0 : A ⟶ B)).app (𝟙_ _) = 0 :=
      (internalHom.flip.obj (𝟙_ _)).map_zero _ _
    have hdouble : (MonoidalClosed.pre (L_S.map s)).app (𝟙_ _) = 0 ↔ L_S.map s = 0 := by
      constructor
      · intro h
        apply (cancel_mono (TauCeti.doubleDualMap (L_S.obj F))).mp
        rw [Limits.zero_comp, TauCeti.doubleDualMap_naturality, h, hzero, Limits.comp_zero]
      · intro h
        rw [h, hzero]
    have hn := (MonoidalClosed.pre (L_S.map s)).naturality (Functor.Monoidal.εIso L_S).inv
    have htarget : (MonoidalClosed.pre (L_S.map s)).app (L_S.obj (𝟙_ _)) = 0 ↔
        (MonoidalClosed.pre (L_S.map s)).app (𝟙_ _) = 0 := by
      constructor
      · intro h
        apply (cancel_epi ((ihom (L_S.obj F)).map (Functor.Monoidal.εIso L_S).inv)).mp
        rw [hn, h, Limits.zero_comp, Limits.comp_zero]
      · intro h
        apply (cancel_mono ((ihom (L_S.obj (𝟙_ _))).map (Functor.Monoidal.εIso L_S).inv)).mp
        rw [← hn, h, Limits.comp_zero, Limits.zero_comp]
    have hcomp := L_S.map_pre_app_comp_ihomComparison_app s (𝟙_ (SheafOfModules.{u + 1} R))
    have hsource : L_S.map ((MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R))) = 0 ↔
        (MonoidalClosed.pre (L_S.map s)).app (L_S.obj (𝟙_ (SheafOfModules.{u + 1} R))) = 0 := by
      constructor
      · intro h
        apply (cancel_epi ((L_S.ihomComparison F).app (𝟙_ (SheafOfModules.{u + 1} R)))).mp
        rw [← hcomp, h, Limits.zero_comp, Limits.comp_zero]
      · intro h
        apply (cancel_mono ((L_S.ihomComparison (𝟙_ (SheafOfModules.{u + 1} R))).app
          (𝟙_ (SheafOfModules.{u + 1} R)))).mp
        rw [hcomp, h, Limits.comp_zero, Limits.zero_comp]
    exact (hsource.trans (htarget.trans hdouble)).symm
  have hdual_iff : L_S.map ((MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R))) = 0 ↔
      L_S.map sDual = 0 := by
    let uIso := MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1} R)
    have : IsIso (L_S.map uIso.hom) := inferInstanceAs (IsIso (L_S.mapIso uIso).hom)
    have hmap : L_S.map sDual =
        L_S.map ((MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R))) ≫
          L_S.map uIso.hom :=
      L_S.map_comp _ _
    rw [hmap]
    constructor
    · intro h
      rw [h, Limits.zero_comp]
    · intro h
      exact (cancel_mono (L_S.map uIso.hom)).mp (h.trans (Limits.zero_comp).symm)
  have himage_iff : L_S.map sDual = 0 ↔ L_S.map (Abelian.image.ι sDual) = 0 := by
    have hfact : L_S.map sDual =
        L_S.map (Abelian.factorThruImage sDual) ≫ L_S.map (Abelian.image.ι sDual) :=
      (congrArg L_S.map (Abelian.image.fac sDual)).symm.trans (L_S.map_comp _ _)
    have : Epi (Abelian.factorThruImage sDual) := Abelian.instEpiFactorThruImage sDual
    have := Functor.preservesEpimorphisms_of_adjunction
      (Sheaf.modulePullbackDirectImageAdjunction _ _ r_S)
    have : Epi (L_S.map (Abelian.factorThruImage sDual)) := Functor.map_epi _ _
    constructor
    · intro h
      apply (cancel_epi (L_S.map (Abelian.factorThruImage sDual))).mp
      rw [← hfact, h, Limits.comp_zero]
    · intro h
      rw [hfact, h, Limits.comp_zero]
  exact hpre_iff.trans (hdual_iff.trans himage_iff)

private theorem etaleZariskiPullback_unitIso (T : Scheme.{u}) :
    Nonempty ((Sheaf.modulePullback.{u + 1}
        (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism T)).obj
          ((SchemeEtaleZariski.nativeZariskiModuleLift T).obj
            (SheafOfModules.unit T.ringCatSheaf)) ≅
      𝟙_ (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))) := by
  obtain ⟨e_unit⟩ := nativeZariskiModuleLift_unitIso T
  let ε_T := SchemeEtaleZariski.etaleZariskiRingedToposMorphism T
  let π_T := Sheaf.modulePullback.{u + 1}
    (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor) ε_T
  let : π_T.Monoidal := Sheaf.modulePullbackMonoidal.{u + 1} _ _ ε_T
  exact ⟨π_T.mapIso e_unit ≪≫ (Functor.Monoidal.εIso π_T).symm⟩

private theorem etalePullback_unitIso
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (T : Scheme.{u}) (u : StackInGroupoids.Hom (schemeStack T) X) :
    Nonempty (𝟙_ (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) ≅
      (Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford T))).obj
          (𝟙_ (SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing X.toSchPseudofunctor))))) := by
  let t_et := inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford T)
  let L_t := Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor) t_et
  let : L_t.Monoidal := Sheaf.modulePullbackMonoidal.{u + 1} _ _ t_et
  exact ⟨Functor.Monoidal.εIso L_t⟩

private theorem etaleSection_descends_to_zariski
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F)
    (T : Scheme.{u}) (u : StackInGroupoids.Hom (schemeStack T) X) :
    ∃ (M_T : T.Modules) (_ : Scheme.Modules.isFiniteLocallyFree T M_T)
      (σ_T : SheafOfModules.unit T.ringCatSheaf ⟶ M_T),
      ∀ (S : Scheme.{u}) (f : S ⟶ T),
        (Scheme.Modules.pullback f).map σ_T = 0 ↔
          (Sheaf.modulePullback.{u + 1}
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
            (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism (schemeStackMap f)
              (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))).map
            ((Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford T))).map s) = 0 := by
  let t_et := inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford T)
  let L_t := Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor) t_et
  let F_T := L_t.obj F
  have hFT : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) F_T :=
    etalePullback_isFiniteLocallyFree hX F hF T u
  obtain ⟨M_T, hM_T, ⟨e_dir⟩⟩ := etaleFiniteLocallyFree_zariskiDirectImageIso T F_T hFT
  have hFT_qc : SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) F_T := by
    have : F_T.IsLocallyFree := hFT.1
    exact SheafOfModules.instIsQuasicoherentOfIsLocallyFree F_T
  let R_ZT := TauCeti.SheafOfModules.ringCatSheaf
    (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  have hMT_lift_qc : SheafOfModules.isQuasicoherent R_ZT
      ((SchemeEtaleZariski.nativeZariskiModuleLift T).obj M_T) :=
    (SheafOfModules.isQuasicoherent R_ZT).prop_of_iso e_dir.symm
      ((SchemeEtaleZariski.etaleZariskiQcEquivalenceData T).2.2 F_T hFT_qc)
  obtain ⟨e₀a⟩ := etaleZariskiPullback_unitIso T
  obtain ⟨e₀b⟩ := etalePullback_unitIso hX T u
  let e₀ := e₀a ≪≫ e₀b
  obtain ⟨σ_T, e₁, hσ_eq⟩ := full_adjunction_section_lift
    (A₀ := (SheafOfModules.unit T.ringCatSheaf : T.Modules)) (B₀ := M_T)
    (SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful T).1
    ((SchemeEtaleZariski.etaleZariskiQcEquivalenceData T).1 _ hMT_lift_qc)
    ((SchemeEtaleZariski.etaleZariskiQcEquivalenceData T).2.1 F_T hFT_qc)
    e_dir e₀ (L_t.map s)
  refine ⟨M_T, hM_T, σ_T, fun S f => ?_⟩
  let fE := inducedEtaleRingedToposMorphism (schemeStackMap f)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
  refine (zariskiPullback_eq_zero_iff_etalePullback f hMT_lift_qc σ_T).trans ?_
  let e₀' := (Sheaf.modulePullback.{u + 1} _ _ fE).mapIso e₀
  let e₁' := (Sheaf.modulePullback.{u + 1} _ _ fE).mapIso e₁
  have hmap : (Sheaf.modulePullback.{u + 1} _ _ fE).map
      ((Sheaf.modulePullback.{u + 1}
        (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism T)).map
        ((SchemeEtaleZariski.nativeZariskiModuleLift T).map σ_T)) =
      e₀'.hom ≫ (Sheaf.modulePullback.{u + 1} _ _ fE).map (L_t.map s) ≫ e₁'.inv := by
    rw [hσ_eq, Functor.map_comp, Functor.map_comp]
    rfl
  rw [hmap]
  constructor
  · intro h
    calc (Sheaf.modulePullback.{u + 1} _ _ fE).map (L_t.map s)
        = e₀'.inv ≫ ((e₀'.hom ≫ (Sheaf.modulePullback.{u + 1} _ _ fE).map (L_t.map s) ≫
            e₁'.inv) ≫ e₁'.hom) := by
          rw [Category.assoc, Category.assoc, e₁'.inv_hom_id, Category.comp_id,
            ← Category.assoc, e₀'.inv_hom_id, Category.id_comp]
      _ = e₀'.inv ≫ (0 ≫ e₁'.hom) := by rw [h]
      _ = 0 := by rw [Limits.zero_comp, Limits.comp_zero]
  · intro h
    rw [h, Limits.zero_comp, Limits.comp_zero]

/-- For a finite locally free `O_X`-module `F` on the small étale site of a Deligne–Mumford stack
`X` and a section `s : O_X ⟶ F`, and for every scheme test `t : h_T ⟶ X`, the zero locus of the
pulled-back section over `T` is a closed subscheme `J.subscheme` of `T`: a morphism `f : S ⟶ T`
factors through `J.subscheme` if and only if the test object determined by `t` and `f` satisfies
the zero-locus object property `P` of `locallyFreeSectionZero_isClosedSubstack`. The scheme-level
input is `Scheme.scheme_vanishing_representation` at arbitrary schemes in universe `u`, with no
complex-base or constant-rank hypothesis, and with the factorization condition stated for both
the pulled-back section and the pulled-back image inclusion. -/
@[blueprint "locally_free_section_zero_fiber_representation"]
theorem locallyFreeSectionZero_fiberRepresentation
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F) :
    let R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let sDual : SheafOfModules.dual.{u + 1} F ⟶ SheafOfModules.unit.{u + 1} R :=
      (MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R)) ≫
        (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1} R)).hom
    let P : X.toSchPseudofunctor.ObjectProperty :=
      ⟨fun T x =>
        (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T.as.unop).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism
            (projectiveBundlePoint (⟨T.as.unop, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
            hX (schemeStack_isDeligneMumford T.as.unop))).map
          (Abelian.image.ι sDual) = 0⟩
    ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor),
      ∃ J : T.IdealSheafData,
        ∀ (S : Scheme.{u}) (f : S ⟶ T),
          (∃ g : S ⟶ J.subscheme, g ≫ J.subschemeι = f) ↔
            P.prop ⟨op S⟩ ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f))) := by
  dsimp only
  intro T t
  let x_T : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨T, (t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))⟩
  obtain ⟨M_T, hM_T, σ_T, hσ_pull⟩ :=
    etaleSection_descends_to_zariski hX F hF s T (projectiveBundlePoint x_T)
  let := TauCeti.SheafOfModules.monoidalCategory T.sheaf
  let := TauCeti.SheafOfModules.monoidalClosed T.sheaf
  let : (SheafOfModules.dual.{u} M_T).IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent T).obj
      (FiniteLocallyFreeSheaf.dual ⟨M_T, hM_T⟩)).property
  let dualEval : SheafOfModules.dual.{u} M_T ⟶ SheafOfModules.unit T.ringCatSheaf :=
    (MonoidalClosed.pre (C := T.Modules) (B := 𝟙_ T.Modules) σ_T).app (𝟙_ T.Modules) ≫
      (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit T.ringCatSheaf)).hom
  let J : T.IdealSheafData := Scheme.Modules.Hom.imageIdealSheaf dualEval
  have hRep := (Scheme.scheme_vanishing_representation T M_T hM_T σ_T).2
  refine ⟨J, fun S f => ?_⟩
  have h1 : (∃ g : S ⟶ J.subscheme, g ≫ J.subschemeι = f) ↔
      (Scheme.Modules.pullback f).map σ_T = 0 := (hRep S f).1
  have h2 := etalePullback_comp_zero_iff hX s t f
  have h3 := etalePullback_section_zero_iff_imageDual_zero hX F hF s S
    (projectiveBundlePoint (⟨S, (t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f))⟩ :
      X.toSchPseudofunctor.CoGrothendieck))
  exact h1.trans ((hσ_pull S f).trans (h2.trans h3))

end HodgeAtoms.Stack
