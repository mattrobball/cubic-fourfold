module
import StacksFrontier.Algebra.Homology.DerivedCategory.NatTransMapDerivedCategoryShift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.adj_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shift_detect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.totalPullbackTwoMorphismComparison_cochain_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack
universe w
attribute [local instance] _root_.Child1
/-- The two-morphism comparison of total pullbacks commutes with shifts. -/
theorem bigJFixed_two_shift
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {f f' : Sheaf.RingedToposMorphism R S}
    [(Sheaf.modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback R S f').Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (a : Sheaf.RingedToposMorphism.Iso f f')
    :
    letI := unboundedTotalDirectImageCommShift f
    letI := unboundedTotalDirectImageCommShift f'
    letI : (ringedToposTotalLeftPullback R S f).CommShift ℤ := (derivedPullbackDirectImageAdjunction R S f).derivedAdj.leftAdjointCommShift ℤ
    letI : (ringedToposTotalLeftPullback R S f').CommShift ℤ := (derivedPullbackDirectImageAdjunction R S f').derivedAdj.leftAdjointCommShift ℤ
    let t : ringedToposTotalLeftPullback R S f ⟶ ringedToposTotalLeftPullback R S f' := (totalPullbackTwoMorphismComparison a).hom
    NatTrans.CommShift t ℤ := by
  let := unboundedTotalDirectImageCommShift f
  let := unboundedTotalDirectImageCommShift f'
  let : (ringedToposTotalLeftPullback R S f).CommShift ℤ := (derivedPullbackDirectImageAdjunction R S f).derivedAdj.leftAdjointCommShift ℤ
  let : (ringedToposTotalLeftPullback R S f').CommShift ℤ := (derivedPullbackDirectImageAdjunction R S f').derivedAdj.leftAdjointCommShift ℤ
  let t : ringedToposTotalLeftPullback R S f ⟶ ringedToposTotalLeftPullback R S f' := (totalPullbackTwoMorphismComparison a).hom
  have hf : NatTrans.CommShift (ringedToposPullbackCochainComparison R S f) ℤ := bigJFixed_adj_shift f
  have hf' := bigJFixed_adj_shift f'
  let u := ringedToposPullbackCochainComparison R S f'
  let v := ringedToposPullbackCochainComparison R S f ≫ Functor.whiskerRight
    (NatTrans.mapHomologicalComplex (modulePullbackTwoIso a).hom (ComplexShape.up ℤ)) DerivedCategory.Q
  have hu : NatTrans.CommShift u ℤ := hf'
  have hv : NatTrans.CommShift v ℤ := by unfold v; infer_instance
  refine bigJFixed_shift_detect DerivedCategory.Q _ _ _ t
    u v (totalPullbackTwoMorphismComparison_cochain_app a) ?_
  intro Y
  let Q := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))
  obtain ⟨A⟩ := (FlatKResolution.exists R).1 (Q.objPreimage Y)
  have : QuasiIso A.toK := A.quasi_iso
  exact ⟨A.P, ⟨asIso (Q.map A.toK) ≪≫ Q.objObjPreimageIso Y⟩,
    cochainComparison_isIso_of_flat_kflat R S f' A.P A.flat_terms A.kFlat⟩

end HodgeAtoms.Stack
