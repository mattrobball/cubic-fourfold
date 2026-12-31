module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_comparison_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.derived_square_inv
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CotangentLocal
open CochainComplex DerivedCategory
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B C : Sheaf J CommRingCat.{w}}
  (α : A ⟶ B) (β : B ⟶ C)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]

attribute [local irreducible] ringedInverseImage
attribute [local implicit_reducible] ringedToposMorphismOfRingMap RingedToposMorphism.id
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On the source of the cotangent triangle, transfer is the inverse
derived pullback square followed by the pulled-back cotangent map. -/
theorem coneSpecialization_transferSource
    {D' : Type w} [SmallCategory D'] {J' : GrothendieckTopology D'}
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A' B' C' : Sheaf J' CommRingCat.{w}} (α' : A' ⟶ B') (β' : B' ⟶ C')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C'))]
    (g : RingedToposMorphism C C')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (b : (ringedInverseImage g.geometric).obj B ⟶ B')
    (ha : (ringedInverseImage g.geometric).map α ≫ b = a ≫ α') :
    let f : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B C' := ⟨g.geometric, b ≫ β'⟩
    let i := ringedToposMorphismOfRingMap β
    let j := ringedToposMorphismOfRingMap β'
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B' C' j).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' p).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (i.comp g)).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (f.comp j)).choose
    let L := cotangentCochainComplexOfSheafMap α
    let U := (modulePullback B C i).mapHomologicalComplex (ComplexShape.up ℤ)
    let V := (modulePullback B' C' j).mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ (σ : RingedToposMorphism.Iso p (i.comp g)) (τ : RingedToposMorphism.Iso p (f.comp j)),
    let r := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i g)).symm (ComplexShape.up ℤ)
    let t := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso τ).trans (modulePullbackCompIso f j)).symm (ComplexShape.up ℤ)
    let l := r.hom.app L ≫ t.inv.app L ≫ V.map (cotangentTransferComplexMap α α' f a ha)
    letI := isIso_pullbackCochainComparison_cotangent α i
    (ringedToposPullbackCochainComparison C C' g).app (U.obj L) ≫ Q.map l =
      (ringedToposTotalLeftPullback C C' g).map
        (inv ((ringedToposPullbackCochainComparison B C i).app L)) ≫
      (ringedToposDerivedPullbackSquareIso i j f g ((ringedToposIsoSymm σ).trans τ)).inv.app (Q.obj L) ≫
      (ringedToposTotalLeftPullback B' C' j).map (ringedToposCotangentMap α α' f a ha) ≫
      (ringedToposPullbackCochainComparison B' C' j).app (cotangentCochainComplexOfSheafMap α') := by
  refine fun σ τ => ?_
  let f : RingedToposMorphism B B' := ⟨g.geometric, b⟩
  let i := ringedToposMorphismOfRingMap β
  let j := ringedToposMorphismOfRingMap β'
  let p : RingedToposMorphism B C' := ⟨g.geometric, b ≫ β'⟩
  let L := cotangentCochainComplexOfSheafMap α
  let := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B' C' j).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B C' p).choose
  let U := (modulePullback B C i).mapHomologicalComplex (ComplexShape.up ℤ)
  let V := (modulePullback B' C' j).mapHomologicalComplex (ComplexShape.up ℤ)
  let r := Functor.mapHomologicalComplexCompIso
    ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i g)).symm (ComplexShape.up ℤ)
  let t := Functor.mapHomologicalComplexCompIso
    ((modulePullbackTwoIso τ).trans (modulePullbackCompIso f j)).symm (ComplexShape.up ℤ)
  let n := cotangentTransferComplexMap α α' f a ha
  let l := r.hom.app L ≫ t.inv.app L ≫ V.map n
  let := isIso_pullbackCochainComparison_cotangent α i
  have h := ringedToposDerivedPullbackSquareIso_inv_cochain i j f g
    ((ringedToposIsoSymm σ).trans τ) L (U.obj L) (U.obj L)
    (cotangentCochainComplexOfSheafMap α') (Iso.refl _)
    (inv ((ringedToposPullbackCochainComparison B C i).app L)) (𝟙 _)
    (by simp) n l (by
      simp only [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.comp_id]
      unfold l
      ext k
      simp only [r,t,HomologicalComplex.comp_f,
        mapCochainSquare_app_f,Functor.mapHomologicalComplexCompIso_hom_app_f,
        Functor.mapHomologicalComplexCompIso_inv_app_f,modulePullbackTwoIso_trans,
        modulePullbackTwoIso_ringedToposIsoSymm,Iso.trans_hom,Iso.trans_inv,
        Iso.symm_hom,Iso.symm_inv,NatTrans.comp_app,Category.assoc]
      simp [V])
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at h
  dsimp only
  rw [ringedToposCotangentMap_eq_transferMap]
  exact h.symm
end HodgeAtoms.Stack
