module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_has_finite_local_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_isSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.finite_locally_free_etale_zariski_value_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_direct_image_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.zariski_finite_locally_free_of_etale

/-!
Finite locally free modules on small étale sites: pullback along a scheme chart of a
Deligne–Mumford stack stays finite locally free, and on a scheme such a module has a finite
locally free Zariski model whose native lift is its Zariski direct image.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The module pullback of a finite locally free small-étale module on a Deligne–Mumford stack
along a scheme chart `h_T ⟶ X` is finite locally free. -/
theorem etalePullback_isFiniteLocallyFree
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (T : Scheme.{u}) (u : StackInGroupoids.Hom (schemeStack T) X) :
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
      ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford T))).obj F) := by
  let t_et := inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford T)
  obtain ⟨q, hq, hqft⟩ := HodgeAtoms.exists_finite_local_bases
    (R := structureSheafCommRing X.toSchPseudofunctor) F hF
  have hqfin : ∀ i, Finite (q.generators i).I := fun i => (hqft.isFiniteType i).finite
  obtain ⟨f_st, -, -, hA, hTrans⟩ :=
    StacksBridge.ringedToposModulePullback_locallyFreeData_of_isLocallyFreeOnSite
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      t_et F q hq hqfin
  obtain ⟨q', hq', eI, -, gI⟩ :=
    hTrans (Stacks.AlgebraicGeometry.RingedToposHom.isLocallyFreeOnSite_pullbackModules f_st F hA)
  have := hq'
  have : ∀ Y : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor,
      HasSheafify ((etaleTopology (schemeStack T).toSchPseudofunctor).over Y)
        AddCommGrpCat.{u + 1} :=
    fun Y => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : q'.IsFiniteType :=
    ⟨fun i => by
      have : Finite (q.generators (eI i)).I := hqfin (eI i)
      exact ⟨Finite.of_equiv _ (Classical.choice (gI i)).symm⟩⟩
  exact ⟨q'.isLocallyFree, q'.isFinitePresentation⟩

/-- A finite locally free module on the small étale site of a scheme `T` has a finite locally
free Zariski model whose native Zariski lift is its étale-to-Zariski direct image. -/
theorem etaleFiniteLocallyFree_zariskiDirectImageIso
    (T : Scheme.{u})
    (F_T : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (hFT : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) F_T) :
    ∃ M_T : T.Modules,
      Scheme.Modules.isFiniteLocallyFree T M_T ∧
      Nonempty ((SchemeEtaleZariski.nativeZariskiModuleLift T).obj M_T ≅
        (Sheaf.moduleDirectImage (SchemeEtaleZariski.etaleZariskiRingedToposMorphism T)).obj
          F_T) := by
  obtain ⟨M_T, ⟨e_pres⟩⟩ := smoothSchemeDirectImageDescends T
    (schemeEtaleZariskiModulePresheaf T F_T)
    ⟨⟨schemeEtaleZariskiModulePresheaf T F_T, schemeEtaleZariskiModulePresheaf_isSheaf F_T⟩,
      ⟨Iso.refl _⟩⟩
    (fun U => finiteLocallyFreeEtaleZariskiValueSmall hFT U)
  have hM_T : Scheme.Modules.isFiniteLocallyFree T M_T :=
    zariskiFiniteLocallyFreeOfEtale hFT M_T ⟨e_pres⟩
  let ε_T := SchemeEtaleZariski.etaleZariskiRingedToposMorphism T
  let e_pre : (SchemeEtaleZariski.nativeZariskiPresheafLift T).obj M_T ≅
      ((Sheaf.moduleDirectImage ε_T).obj F_T).val := by
    let e_site : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
    refine PresheafOfModules.isoMk (fun U => ?_) (fun {U V} i => ?_)
    · let W : T.Opensᵒᵖ := e_site.inverse.op.obj U
      let homU : ((SchemeEtaleZariski.nativeZariskiPresheafLift T).obj M_T).obj U ⟶
          (((Sheaf.moduleDirectImage ε_T).obj F_T).val).obj U :=
        ModuleCat.ofHom
          (X := ((SchemeEtaleZariski.nativeZariskiPresheafLift T).obj M_T).obj U)
          (Y := (((Sheaf.moduleDirectImage ε_T).obj F_T).val).obj U)
          { toFun := fun m => (e_pres.hom.app W) m
            map_add' := fun m₁ m₂ => map_add (e_pres.hom.app W).hom m₁ m₂
            map_smul' := fun r m => (e_pres.hom.app W).hom.map_smul r.down m }
      let invU : (((Sheaf.moduleDirectImage ε_T).obj F_T).val).obj U ⟶
          ((SchemeEtaleZariski.nativeZariskiPresheafLift T).obj M_T).obj U :=
        ModuleCat.ofHom
          (X := (((Sheaf.moduleDirectImage ε_T).obj F_T).val).obj U)
          (Y := ((SchemeEtaleZariski.nativeZariskiPresheafLift T).obj M_T).obj U)
          { toFun := fun y => (e_pres.inv.app W) y
            map_add' := fun y₁ y₂ => map_add (e_pres.inv.app W).hom y₁ y₂
            map_smul' := fun r y => (e_pres.inv.app W).hom.map_smul r.down y }
      exact
        { hom := homU
          inv := invU
          hom_inv_id := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro m
            exact congrArg (fun f => (f.app W) m) e_pres.hom_inv_id
          inv_hom_id := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro y
            exact congrArg (fun f => (f.app W) y) e_pres.inv_hom_id }
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      exact ConcreteCategory.congr_hom (e_pres.hom.naturality (e_site.inverse.op.map i)) m
  refine ⟨M_T, hM_T, ⟨eqToIso (SchemeEtaleZariski.nativeZariskiModuleLift_obj T M_T) ≪≫
    (PresheafOfModules.sheafification (𝟙 _)).mapIso e_pre ≪≫
    TauCeti.SheafOfModules.sheafificationIso _ ((Sheaf.moduleDirectImage ε_T).obj F_T)⟩⟩

end HodgeAtoms.Stack
