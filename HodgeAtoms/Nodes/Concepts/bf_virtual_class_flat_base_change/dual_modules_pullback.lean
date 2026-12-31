module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- Pull-back of finite locally free modules along a morphism of Deligne–Mumford stacks is
compatible with a duality to the terms of a complex: if `δ : M₀ ⟶ M₁` is dual to the differential
`R⁻¹ ⟶ R⁰`, then its pull-back is dual to the differential of the termwise pull-back of `R`. -/
theorem exists_dualModules_pullback
    {X X' : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (g : StackInGroupoids.Hom X' X)
    (R : CochainComplex (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))) ℤ)
    (R' : CochainComplex (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X'.toSchPseudofunctor))) ℤ)
    (hneg : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)) (R.X (-1)))
    (hzero : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)) (R.X 0))
    (pullback :
      let P := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hX hX')
      letI : P.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
        (inducedEtaleRingedToposMorphism g hX hX')).choose
      Nonempty ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj R ≅ R'))
    (M₁ M₀ : StackFiniteLocallyFreeModule X) (δ : M₀.carrier ⟶ M₁.carrier)
    (d₀ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M₀) ≅ (R.X 0).dual)
    (d₁ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M₁) ≅ (R.X (-1)).dual)
    (hd : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
        (stackFiniteLocallyFree_toEtaleMap δ) ≫ d₁.hom =
      d₀.hom ≫ (MonoidalClosed.pre (R.d (-1) 0)).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)))) :
    ∃ (d₀' : (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀)) ≅ (R'.X 0).dual)
      (d₁' : (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁)) ≅
        (R'.X (-1)).dual),
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
          (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g δ)) ≫ d₁'.hom =
        d₀'.hom ≫ (MonoidalClosed.pre (R'.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X'.toSchPseudofunctor))) := by
  classical
  let OX := structureSheafCommRing X.toSchPseudofunctor
  let OX' := structureSheafCommRing X'.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  let F := Sheaf.modulePullback OX OX' φ
  letI : F.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal OX OX' φ
  letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso OX OX' φ).choose
  let rsX := SheafOfModules.restrictScalars (structureSheafComparison X).hom
  let rsX' := SheafOfModules.restrictScalars (structureSheafComparison X').hom
  obtain ⟨θ⟩ := pullback
  let e0 : F.obj (R.X 0) ≅ R'.X 0 :=
    (HomologicalComplex.eval _ (ComplexShape.up ℤ) 0).mapIso θ
  let e1 : F.obj (R.X (-1)) ≅ R'.X (-1) :=
    (HomologicalComplex.eval _ (ComplexShape.up ℤ) (-1)).mapIso θ
  haveI hdc0 : IsIso (HodgeAtoms.monoidalInternalDualComparison F (R.X 0)) := by
    haveI h := HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree OX (R.X 0) hzero
    haveI h0 : IsIso ((TauCeti.dualTensorIhom (R.X 0)).app (R.X 0)) := inferInstance
    letI : ExactPairing (R.X 0).dual (R.X 0) := TauCeti.exactPairingOfIsIsoDualTensorIhom
    exact HodgeAtoms.monoidalInternalDualComparison_isIso F (R.X 0) (R.X 0).dual
  haveI hdc1 : IsIso (HodgeAtoms.monoidalInternalDualComparison F (R.X (-1))) := by
    haveI h := HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree OX (R.X (-1)) hneg
    haveI h1 : IsIso ((TauCeti.dualTensorIhom (R.X (-1))).app (R.X (-1))) := inferInstance
    letI : ExactPairing (R.X (-1)).dual (R.X (-1)) := TauCeti.exactPairingOfIsIsoDualTensorIhom
    exact HodgeAtoms.monoidalInternalDualComparison_isIso F (R.X (-1)) (R.X (-1)).dual
  let dc0 : F.obj (R.X 0).dual ≅ (F.obj (R.X 0)).dual :=
    asIso (HodgeAtoms.monoidalInternalDualComparison F (R.X 0))
  let dc1 : F.obj (R.X (-1)).dual ≅ (F.obj (R.X (-1))).dual :=
    asIso (HodgeAtoms.monoidalInternalDualComparison F (R.X (-1)))
  let de0 : (F.obj (R.X 0)).dual ≅ (R'.X 0).dual :=
    { hom := (MonoidalClosed.pre e0.inv).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))
      inv := (MonoidalClosed.pre e0.hom).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e0.hom_inv_id, MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e0.inv_hom_id, MonoidalClosed.pre_id]
        rfl }
  let de1 : (F.obj (R.X (-1))).dual ≅ (R'.X (-1)).dual :=
    { hom := (MonoidalClosed.pre e1.inv).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))
      inv := (MonoidalClosed.pre e1.hom).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e1.hom_inv_id, MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e1.inv_hom_id, MonoidalClosed.pre_id]
        rfl }
  haveI hc0 : IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M₀) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso g hX hX' M₀
  haveI hc1 : IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M₁) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso g hX hX' M₁
  let c0 : F.obj (rsX.obj (stackFiniteLocallyFree_toEtale M₀)) ≅
      rsX'.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀)) :=
    asIso (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M₀)
  let c1 : F.obj (rsX.obj (stackFiniteLocallyFree_toEtale M₁)) ≅
      rsX'.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁)) :=
    asIso (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M₁)
  let d0' : rsX'.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀)) ≅
      (R'.X 0).dual :=
    c0.symm ≪≫ F.mapIso d₀ ≪≫ dc0 ≪≫ de0
  let d1' : rsX'.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁)) ≅
      (R'.X (-1)).dual :=
    c1.symm ≪≫ F.mapIso d₁ ≪≫ dc1 ≪≫ de1
  have hnat : F.map (rsX.map (stackFiniteLocallyFree_toEtaleMap δ)) ≫ c1.hom =
      c0.hom ≫ rsX'.map (stackFiniteLocallyFree_toEtaleMap
        (stackFiniteLocallyFree_pullbackMap g δ)) := by
    simpa [c0, c1, rsX, rsX', F, OX, OX', φ] using
      stackFiniteLocallyFree_etalePullbackComparison_naturality g hX hX' δ
  have hnat_inv : rsX'.map (stackFiniteLocallyFree_toEtaleMap
        (stackFiniteLocallyFree_pullbackMap g δ)) ≫ c1.inv =
      c0.inv ≫ F.map (rsX.map (stackFiniteLocallyFree_toEtaleMap δ)) := by
    have h1 : c0.hom ≫ (rsX'.map (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap g δ)) ≫ c1.inv) =
        c0.hom ≫ (c0.inv ≫ F.map (rsX.map (stackFiniteLocallyFree_toEtaleMap δ))) := by
      calc c0.hom ≫ (rsX'.map (stackFiniteLocallyFree_toEtaleMap
            (stackFiniteLocallyFree_pullbackMap g δ)) ≫ c1.inv)
          = (c0.hom ≫ rsX'.map (stackFiniteLocallyFree_toEtaleMap
              (stackFiniteLocallyFree_pullbackMap g δ))) ≫ c1.inv := by rw [Category.assoc]
        _ = (F.map (rsX.map (stackFiniteLocallyFree_toEtaleMap δ)) ≫ c1.hom) ≫ c1.inv := by
              rw [← hnat]
        _ = F.map (rsX.map (stackFiniteLocallyFree_toEtaleMap δ)) := by
              rw [Category.assoc, c1.hom_inv_id, Category.comp_id]
        _ = c0.hom ≫ (c0.inv ≫ F.map (rsX.map (stackFiniteLocallyFree_toEtaleMap δ))) := by
              rw [← Category.assoc, c0.hom_inv_id, Category.id_comp]
    have h2 := congrArg (fun m => c0.inv ≫ m) h1
    simpa [Category.assoc, c0.hom_inv_id, c0.inv_hom_id] using h2
  have hdF : F.map (rsX.map (stackFiniteLocallyFree_toEtaleMap δ)) ≫ F.map d₁.hom =
      F.map d₀.hom ≫ F.map ((MonoidalClosed.pre (R.d (-1) 0)).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX))) := by
    have h := congrArg F.map hd
    simp only [Functor.map_comp] at h
    simpa [rsX, F, OX] using h
  have hmonoRefl : CategoryTheory.NatTrans.IsMonoidal (Iso.refl F).hom := by
    rw [Iso.refl_hom]
    infer_instance
  have hdualNat : F.map ((MonoidalClosed.pre (R.d (-1) 0)).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX))) ≫ dc1.hom =
      dc0.hom ≫ (MonoidalClosed.pre (F.map (R.d (-1) 0))).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) := by
    haveI := hmonoRefl
    have h := (HodgeAtoms.monoidalInternalDualCoherence F F (𝟭 _) (R.X (-1)) (R.X 0)
      (R.d (-1) 0) (Iso.refl F)).1
    change F.map ((MonoidalClosed.pre (R.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX))) ≫
        HodgeAtoms.monoidalInternalDualComparison F (R.X (-1)) =
      HodgeAtoms.monoidalInternalDualComparison F (R.X 0) ≫
        (MonoidalClosed.pre (F.map (R.d (-1) 0))).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))
    simpa using h
  have hcomm : e1.hom ≫ R'.d (-1) 0 = F.map (R.d (-1) 0) ≫ e0.hom := by
    simpa only [e0, e1, CategoryTheory.Functor.mapIso_hom, HomologicalComplex.eval_map,
      CategoryTheory.Functor.mapHomologicalComplex_obj_d, F, OX, OX', φ] using
      θ.hom.comm (-1) 0
  have hdualComplex :
      de0.hom ≫ (MonoidalClosed.pre (R'.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) =
        (MonoidalClosed.pre (F.map (R.d (-1) 0))).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) ≫ de1.hom := by
    have hpre : MonoidalClosed.pre (e1.hom ≫ R'.d (-1) 0) =
        MonoidalClosed.pre (F.map (R.d (-1) 0) ≫ e0.hom) := congrArg MonoidalClosed.pre hcomm
    rw [MonoidalClosed.pre_map, MonoidalClosed.pre_map] at hpre
    have h := congrArg (fun τ => τ.app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))) hpre
    simp only [NatTrans.comp_app] at h
    have h0i : (MonoidalClosed.pre e0.hom).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) = de0.inv := by
      dsimp only [de0]
    have h1i : (MonoidalClosed.pre e1.hom).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) = de1.inv := by
      dsimp only [de1]
    rw [h1i, h0i] at h
    calc de0.hom ≫ (MonoidalClosed.pre (R'.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))
        = de0.hom ≫ (MonoidalClosed.pre (R'.d (-1) 0)).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) ≫
            (de1.inv ≫ de1.hom) := by
              rw [de1.inv_hom_id, Category.comp_id]
      _ = (de0.hom ≫ ((MonoidalClosed.pre (R'.d (-1) 0)).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) ≫ de1.inv)) ≫
            de1.hom := by simp only [Category.assoc]
      _ = (de0.hom ≫ (de0.inv ≫ (MonoidalClosed.pre (F.map (R.d (-1) 0))).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')))) ≫
            de1.hom := by rw [h]
      _ = ((de0.hom ≫ de0.inv) ≫ (MonoidalClosed.pre (F.map (R.d (-1) 0))).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))) ≫
            de1.hom := by rw [← Category.assoc]
      _ = (MonoidalClosed.pre (F.map (R.d (-1) 0))).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) ≫ de1.hom := by
              rw [de0.hom_inv_id, Category.id_comp]
  have hcalc :
      rsX'.map (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_pullbackMap g δ)) ≫
        (c1.inv ≫ F.map d₁.hom ≫ dc1.hom ≫ de1.hom) =
      (c0.inv ≫ F.map d₀.hom ≫ dc0.hom ≫ de0.hom) ≫
        (MonoidalClosed.pre (R'.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) := by
    calc rsX'.map (stackFiniteLocallyFree_toEtaleMap
            (stackFiniteLocallyFree_pullbackMap g δ)) ≫
          (c1.inv ≫ F.map d₁.hom ≫ dc1.hom ≫ de1.hom)
        = (rsX'.map (stackFiniteLocallyFree_toEtaleMap
              (stackFiniteLocallyFree_pullbackMap g δ)) ≫ c1.inv) ≫
            F.map d₁.hom ≫ dc1.hom ≫ de1.hom := by simp only [Category.assoc]
      _ = (c0.inv ≫ F.map (rsX.map (stackFiniteLocallyFree_toEtaleMap δ))) ≫
            F.map d₁.hom ≫ dc1.hom ≫ de1.hom := by rw [hnat_inv]
      _ = c0.inv ≫ (F.map (rsX.map (stackFiniteLocallyFree_toEtaleMap δ)) ≫
            F.map d₁.hom) ≫ dc1.hom ≫ de1.hom := by simp only [Category.assoc]
      _ = c0.inv ≫ (F.map d₀.hom ≫ F.map ((MonoidalClosed.pre (R.d (-1) 0)).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX)))) ≫
            dc1.hom ≫ de1.hom := by rw [hdF]
      _ = c0.inv ≫ F.map d₀.hom ≫ (F.map ((MonoidalClosed.pre (R.d (-1) 0)).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX))) ≫
            dc1.hom) ≫ de1.hom := by simp only [Category.assoc]
      _ = c0.inv ≫ F.map d₀.hom ≫ (dc0.hom ≫
            (MonoidalClosed.pre (F.map (R.d (-1) 0))).app
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))) ≫
            de1.hom := by rw [hdualNat]
      _ = c0.inv ≫ F.map d₀.hom ≫ dc0.hom ≫
            ((MonoidalClosed.pre (F.map (R.d (-1) 0))).app
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) ≫
              de1.hom) := by simp only [Category.assoc]
      _ = c0.inv ≫ F.map d₀.hom ≫ dc0.hom ≫
            (de0.hom ≫ (MonoidalClosed.pre (R'.d (-1) 0)).app
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))) := by
            rw [← hdualComplex]
      _ = (c0.inv ≫ F.map d₀.hom ≫ dc0.hom ≫ de0.hom) ≫
            (MonoidalClosed.pre (R'.d (-1) 0)).app
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX')) := by
            simp only [Category.assoc]
  refine ⟨d0', d1', ?_⟩
  change rsX'.map (stackFiniteLocallyFree_toEtaleMap
      (stackFiniteLocallyFree_pullbackMap g δ)) ≫
      (c1.inv ≫ F.map d₁.hom ≫ dc1.hom ≫ de1.hom) =
    (c0.inv ≫ F.map d₀.hom ≫ dc0.hom ≫ de0.hom) ≫
      (MonoidalClosed.pre (R'.d (-1) 0)).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf OX'))
  exact hcalc

end HodgeAtoms.Stack
