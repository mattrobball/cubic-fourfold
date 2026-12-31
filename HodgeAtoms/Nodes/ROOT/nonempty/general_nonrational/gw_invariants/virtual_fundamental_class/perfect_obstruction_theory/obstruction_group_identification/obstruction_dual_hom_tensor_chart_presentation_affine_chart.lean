module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_slice_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_scheme_model
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_chart_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe u

theorem affineChartSlicePresentation
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S)
    (M : DifferentialStackModules X)
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M)
    {B C : Scheme.{0}} [IsAffine B]
    (t : (schemeStack B).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (R : SpaceRep f t)
    (eC : R.space ≅ yoneda.obj C)
    (hgprop : let g : C ⟶ B := yoneda.preimage (eC.inv ≫ R.toBase)
      IsProper g ∧ Flat g ∧ LocallyOfFinitePresentation g) :
    let g : C ⟶ B := yoneda.preimage (eC.inv ≫ R.toBase)
    let V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj B, t, ht⟩
    let φ : Sheaf.RingedToposMorphism
        (structureSheafCommRing S.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism f hS hX
    ∃ (a b : ℤ)
      (E : CochainComplex (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack B).toSchPseudofunctor))) ℤ),
      (∀ n : ℤ, (n < a ∨ b < n) → Limits.IsZero (E.X n)) ∧
      (∀ n : ℤ, a ≤ n → n ≤ b →
        SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf (structureSheafCommRing (schemeStack B).toSchPseudofunctor)) (E.X n)) ∧
      Nonempty ((sliceChartDerivedFunctor hS V).obj
          ((unboundedTotalDirectImage φ).obj
            ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj M)) ≅
        (@DerivedCategory.Q (SheafOfModules.{1}
          (ringCatSheaf (structureSheafCommRing (schemeStack B).toSchPseudofunctor))) _
          _ (HasDerivedCategory.standard _)).obj E) := by
  classical
  intro g V φ
  obtain ⟨hproper, hflat, hlfp⟩ := hgprop
  obtain ⟨v, hv, s, hs, hcart⟩ :=
    schemeChartPairOfRep hX hS f t ht R eC
  let U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj C, v, hv⟩
  let RX := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let FC : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor)) :=
    (normalChartSliceModules hX U).obj
      ((SheafOfModules.overFunctor.{1} RX U).obj M)
  have hFC : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor)) FC := by
    obtain ⟨eMP⟩ := HodgeAtoms.etaleSchemeChartPullbackSliceIsoGeneral
      (S := X) hX (T := C) v hv
    let φv : Sheaf.RingedToposMorphism
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack C).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism v hX
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C))
    have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks X.toSchPseudofunctor
    have hMP : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor))
        ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack C).toSchPseudofunctor) φv).obj M) :=
      modulePullback_preserves_isFiniteLocallyFree φv (M := M) hM
    exact (SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor))).prop_of_iso
      (eMP.app M) hMP
  obtain ⟨a, b, E, hEb, hEf, ⟨eScheme⟩⟩ :=
    schemeProperFlatAffinePushforwardPresentation (C := C) (V := B) g FC hFC
  refine ⟨a, b, E, hEb, hEf, ?_⟩
  obtain ⟨c⟩ := derivedChartDirectImageComparison f hS hX V U s hcart
  let F0 : DerivedCategory (DifferentialStackModules X) :=
    (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj M
  have hsingle := sliceChartDerivedFunctor_obj_single hX U M
  obtain ⟨eSingle⟩ := hsingle
  let φ' : Sheaf.RingedToposMorphism
      (structureSheafCommRing (schemeStack B).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack C).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism (algebraicSpaceStackMap s.1)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj B))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C))
  have hφ' : φ' = inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap g)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj B))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C)) := by
    dsimp only [φ']
    rw [hs]
    rfl
  refine ⟨(c.app F0) ≪≫ ?_⟩
  refine (unboundedTotalDirectImage φ').mapIso eSingle ≪≫ ?_
  rw [hφ']
  exact eScheme

end HodgeAtoms.Stack
