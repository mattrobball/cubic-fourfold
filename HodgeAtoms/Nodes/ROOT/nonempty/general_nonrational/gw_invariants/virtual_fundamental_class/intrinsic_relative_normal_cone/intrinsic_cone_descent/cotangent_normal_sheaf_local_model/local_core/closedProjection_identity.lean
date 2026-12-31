module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.identitySquareBase.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_symm_alpha
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.change_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal
universe u
attribute [-instance] ReflQuiver.toQuiver

set_option backward.isDefEq.respectTransparency false in
/-- A projection to a module in degree minus one commutes with the stack identity square. -/
theorem closedProjection_identity {U X : StackInGroupoids.{u}}
    (hU : IsDeligneMumford U) (hX : IsDeligneMumford X)
    (i : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))] :
    let R := structureSheafCommRing U.toSchPseudofunctor
    let g := 𝟙 X.toSchPseudofunctor
    let h := 𝟙 U.toSchPseudofunctor
    let e := (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) i) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) i).symm
    let ηI := inducedEtaleRingedToposMorphism i hX hU
    let ηH := inducedEtaleRingedToposMorphism h hU hU
    let ηG := inducedEtaleRingedToposMorphism g hX hX
    let top : RingedToposMorphism.Iso (ηI.comp ηH) (ηG.comp ηI) :=
      (ringedToposIsoSymm (etaleRingedToposCompositionIso i h hX hU hU)).trans
        ((etaleRingedToposTwoCellIso (f := h ≫ i) (g := i ≫ g) hX hU e).trans
          (etaleRingedToposCompositionIso g i hX hX hU))
    let P := ringedToposTotalLeftPullback R R ηH
    let m := modulePullbackTwoIso.{u+1} (etaleRingedToposIdentityIso U hU) ≪≫ modulePullbackIdIso R
    ∀ (K : SheafOfModules.{u+1} (ringCatSheaf R))
      (π : ringedToposCotangentComplex.{u+1} ηI ⟶ (DerivedCategory.singleFunctor _ (-1)).obj K),
    P.map π ≫ ringedToposSinglePullbackComparison ηH (-1) K ≫
      (DerivedCategory.singleFunctor _ (-1)).map (m.hom.app K) =
        ringedToposCotangentBaseChange ηI ηI ηG ηH top ≫ π := by
  intro R g h e ηI ηH ηG top P m K π
  have hc := ringedToposCotangentBaseChange_identityIso ηI top (etaleRingedToposIdentityIso U hU)
    (squareBaseRingMap_identityIso ηI top (etaleRingedToposIdentityIso U hU)
      (etaleRingedToposIdentityIso X hX) (by
        obtain ⟨c, hc, h₁⟩ := etaleRingedTopos_leftUnit hX hU i
        obtain ⟨r, hr, h₂⟩ := etaleRingedTopos_rightUnit hX hU i
        simp only [top, e, g, h, ηI, etaleRingedToposTwoCellIso_trans,
          RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha,
          etaleRingedToposTwoCellIso_symm_alpha, h₁, h₂, hc, hr]
        apply Iso.ext
        simp))
  dsimp only at hc
  rw [← dmDerivedPullbackIdentityIso_eq hU] at hc
  have hn := (dmDerivedPullbackIdentityIso U hU).hom.naturality π
  rw [dmDerivedPullbackIdentityIso_single hU (-1) K] at hn
  rw [hc]
  exact hn
end HodgeAtoms.Stack.CotangentLocal
