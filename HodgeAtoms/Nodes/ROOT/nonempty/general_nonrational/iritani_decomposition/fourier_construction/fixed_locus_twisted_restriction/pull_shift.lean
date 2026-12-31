module
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.adj_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shift_detect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.totalPullbackCompositionComparison_cochain_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack
universe w
attribute [local instance] _root_.Child1
/-- The composition comparison for total pullbacks commutes with shifts. -/
theorem bigJFixed_pull_shift
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    [(Sheaf.modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback S T g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    :
    letI := unboundedTotalDirectImageCommShift f
    letI := unboundedTotalDirectImageCommShift g
    letI := unboundedTotalDirectImageCommShift (f.comp g)
    letI : (ringedToposTotalLeftPullback R S f).CommShift ℤ :=
      (derivedPullbackDirectImageAdjunction R S f).derivedAdj.leftAdjointCommShift ℤ
    letI : (ringedToposTotalLeftPullback S T g).CommShift ℤ :=
      (derivedPullbackDirectImageAdjunction S T g).derivedAdj.leftAdjointCommShift ℤ
    letI : (ringedToposTotalLeftPullback R T (f.comp g)).CommShift ℤ :=
      (derivedPullbackDirectImageAdjunction R T (f.comp g)).derivedAdj.leftAdjointCommShift ℤ
    let t : ringedToposTotalLeftPullback R T (f.comp g) ≅
        ringedToposTotalLeftPullback R S f ⋙ ringedToposTotalLeftPullback S T g :=
      totalPullbackCompositionComparison f g
    NatTrans.CommShift t.hom ℤ := by
  let := unboundedTotalDirectImageCommShift f
  let := unboundedTotalDirectImageCommShift g
  let := unboundedTotalDirectImageCommShift (f.comp g)
  let : (ringedToposTotalLeftPullback R S f).CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction R S f).derivedAdj.leftAdjointCommShift ℤ
  let : (ringedToposTotalLeftPullback S T g).CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction S T g).derivedAdj.leftAdjointCommShift ℤ
  let : (ringedToposTotalLeftPullback R T (f.comp g)).CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction R T (f.comp g)).derivedAdj.leftAdjointCommShift ℤ
  let t : ringedToposTotalLeftPullback R T (f.comp g) ≅
      ringedToposTotalLeftPullback R S f ⋙ ringedToposTotalLeftPullback S T g :=
    totalPullbackCompositionComparison f g
  let P := (modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)
  let Q := (modulePullback S T g).mapHomologicalComplex (ComplexShape.up ℤ)
  let L := ringedToposTotalLeftPullback S T g
  let α := ringedToposPullbackCochainComparison R S f
  let β := ringedToposPullbackCochainComparison S T g
  let γ := ringedToposPullbackCochainComparison R T (f.comp g)
  have hf : NatTrans.CommShift α ℤ := bigJFixed_adj_shift f
  have hg : NatTrans.CommShift β ℤ := bigJFixed_adj_shift g
  have hc : NatTrans.CommShift γ ℤ := bigJFixed_adj_shift (f.comp g)
  let e := Functor.mapHomologicalComplexCompIso (modulePullbackCompIso f g).symm (ComplexShape.up ℤ)
  have he : NatTrans.CommShift e.hom ℤ :=
    Stacks.Cohomology.BaseChange.natTransCommShift_mapHomologicalComplexCompIso _
  let u := (Functor.associator _ _ L).inv ≫ Functor.whiskerRight α L ≫
    (Functor.associator _ _ L).hom ≫ Functor.whiskerLeft P β ≫
    (Functor.associator P Q DerivedCategory.Q).inv
  let v := γ ≫ Functor.whiskerRight e.inv DerivedCategory.Q
  have hu : NatTrans.CommShift u ℤ := by unfold u; infer_instance
  have hv : NatTrans.CommShift v ℤ := by unfold v; infer_instance
  have ht (X) : t.hom.app (DerivedCategory.Q.obj X) ≫ u.app X = v.app X := by
    simp only [u, v, NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp]
    erw [Category.comp_id]
    exact totalPullbackCompositionComparison_cochain_app f g X
  refine bigJFixed_shift_detect DerivedCategory.Q _ _ _ t.hom u v ht ?_
  intro Y
  let Z := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))
  obtain ⟨A⟩ := (FlatKResolution.exists R).1 (Z.objPreimage Y)
  have : QuasiIso A.toK := A.quasi_iso
  refine ⟨A.P, ⟨asIso (Z.map A.toK) ≪≫ Z.objObjPreimageIso Y⟩, ?_⟩
  have hv' : IsIso (γ.app A.P) :=
    cochainComparison_isIso_of_flat_kflat R T (f.comp g) A.P A.flat_terms A.kFlat
  have hu' := (Iso.eq_inv_comp (t.app (Z.obj A.P))).mpr (ht A.P)
  rw [hu']
  unfold v
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

end HodgeAtoms.Stack
