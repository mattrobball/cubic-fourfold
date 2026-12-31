module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.factorization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.local_projection
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] smallEtaleHasDerivedCategory
/-- The inverse comparison of the ringed square is the composition comparison
through the given stack cell. -/
theorem coneSpecialization_chartSquareIso
    {X U Y V : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (hV : IsDeligneMumford V)
    (i : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (j : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : V.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    (rx : h ≫ i ≅ j ≫ g)
    (P : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :
    let ηI := inducedEtaleRingedToposMorphism i hX hU
    let ηJ := inducedEtaleRingedToposMorphism j hY hV
    let ηG := inducedEtaleRingedToposMorphism g hX hY
    let ηH := inducedEtaleRingedToposMorphism h hU hV
    let top := (ringedToposIsoSymm (etaleRingedToposCompositionIso i h hX hU hV)).trans
      ((etaleRingedToposTwoCellIso (f := h ≫ i) (g := j ≫ g) hX hV rx).trans
        (etaleRingedToposCompositionIso g j hX hY hV))
    (ringedToposDerivedPullbackSquareIso ηI ηJ ηG ηH top).inv.app P =
      (dmDerivedPullbackCompIso i h hX hU hV).inv.app P ≫
      (dmEtaleDerivedTwoMorphism hX hV rx).hom.app P ≫
      (dmDerivedPullbackCompIso g j hX hY hV).hom.app P := by
  intro ηI ηJ ηG ηH top
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηI).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηI).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηJ).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηJ).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηG).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηG).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηH).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηH).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (ηI.comp ηH)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (ηI.comp ηH)).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (ηG.comp ηJ)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (ηG.comp ηJ)).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (inducedEtaleRingedToposMorphism (h ≫ i) hX hV)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (inducedEtaleRingedToposMorphism (h ≫ i) hX hV)).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (inducedEtaleRingedToposMorphism (j ≫ g) hX hV)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (inducedEtaleRingedToposMorphism (j ≫ g) hX hV)).choose_spec.2
  rw [ringedToposDerivedPullbackSquareIso_eq_factorization, dmDerivedPullbackCompIso_eq,
    dmDerivedPullbackCompIso_eq, dmEtaleDerivedTwoMorphism_eq]
  unfold top
  erw [totalPullbackTwoMorphismComparison_trans
    (ringedToposIsoSymm (etaleRingedToposCompositionIso i h hX hU hV))
    ((etaleRingedToposTwoCellIso (f := h ≫ i) (g := j ≫ g) hX hV rx).trans (etaleRingedToposCompositionIso g j hX hY hV)),
    totalPullbackTwoMorphismComparison_trans (etaleRingedToposTwoCellIso (f := h ≫ i) (g := j ≫ g) hX hV rx) (etaleRingedToposCompositionIso g j hX hY hV)]
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, NatTrans.comp_app,
    totalPullbackTwoMorphismComparison_symm, Category.assoc]
  erw [Category.assoc]
  rfl
end HodgeAtoms.Stack
