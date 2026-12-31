module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.two_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {X Y Z : StackInGroupoids.{u}}
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))]

/-- A pasted stack triangle acts compatibly on derived and termwise pullback. -/
theorem dmPullbackCochain_paste
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {j : StackInGroupoids.Hom Z X}
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) j (g.vcomp f))
    (K : CochainComplex (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing X))) ℤ) :
    let F := inducedEtaleRingedToposMorphism f hX hY
    let G := inducedEtaleRingedToposMorphism g hY hZ
    let J := inducedEtaleRingedToposMorphism j hX hZ
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ J).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ J).choose_spec.2
    let m := modulePullbackTwoIso.{u+1} (etaleRingedToposTwoCellIso hX hZ a) ≪≫
      modulePullbackTwoIso.{u+1} (etaleRingedToposCompositionIso f g hX hY hZ) ≪≫ modulePullbackCompIso.{u+1} F G
    (dmEtaleDerivedTwoMorphism hX hZ a).hom.app (DerivedCategory.Q.obj K) ≫
      (dmDerivedPullbackCompIso f g hX hY hZ).hom.app (DerivedCategory.Q.obj K) ≫
      (dmStackDerivedPullback g hY hZ).map ((ringedToposPullbackCochainComparison _ _ F).app K) ≫
      (ringedToposPullbackCochainComparison _ _ G).app
        (((modulePullback _ _ F).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
    (ringedToposPullbackCochainComparison _ _ J).app K ≫
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K) := by
  intro F G J m
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose_spec.2
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose_spec.2
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ J).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ J).choose_spec.2

  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ (inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ)).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ (inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ)).choose_spec.2
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp F G)).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp F G)).choose_spec.2

  have h := ringedToposPullbackCochainComparison_two_comp F G J
    (RingedToposMorphism.Iso.trans (etaleRingedToposTwoCellIso hX hZ a)
      (etaleRingedToposCompositionIso f g hX hY hZ)) K
  have he := totalPullbackTwoMorphismComparison_trans (etaleRingedToposTwoCellIso hX hZ a)
    (etaleRingedToposCompositionIso f g hX hY hZ)
  have hm := modulePullbackTwoIso_trans.{u+1} (etaleRingedToposTwoCellIso hX hZ a)
    (etaleRingedToposCompositionIso f g hX hY hZ)
  erw [he, hm,
    ← DerivedCategory.Q.map_comp] at h
  erw [dmEtaleDerivedTwoMorphism_eq hX hZ a, dmDerivedPullbackCompIso_eq f g hX hY hZ]
  simp only [Iso.trans_hom, NatTrans.comp_app] at h ⊢
  erw [Category.assoc] at h
  erw [Category.assoc]
  refine h.trans ?_
  apply congrArg (_ ≫ ·)
  apply congrArg DerivedCategory.Q.map
  ext n : 1
  change (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
  exact Category.assoc _ _ _

end HodgeAtoms.Stack
