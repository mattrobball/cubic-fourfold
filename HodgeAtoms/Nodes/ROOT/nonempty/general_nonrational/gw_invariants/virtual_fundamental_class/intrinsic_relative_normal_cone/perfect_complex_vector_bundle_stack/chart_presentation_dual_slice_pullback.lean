module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_slice_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_total_left_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_total_left_pullback_monoidal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack MonoidalCategory
open CategoryTheory.Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option quotPrecheck false in
local notation "UetOf(" F ", " hF ", " hStk ", " W ", " wW ", " hwW ")" =>
  (⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj W,
    (wW : (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj W)).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor), hwW⟩ :
    AlgebraicSpaceEtaleObject (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "AchartOf(" F ", " hF ", " hStk ", " W ", " wW ", " hwW ")" =>
  (⟨UetOf(F, hF, hStk, W, wW, hwW), W, Iso.refl _⟩ :
    SchemeChartEtaleObjectData (sliceExtension F))

set_option quotPrecheck false in
local notation "qAOf(" F ", " hF ", " hStk ", " W ", " wW ", " hwW ")" =>
  ((schemeChartToBigFlat F ⋙ AsSmall.up).obj AchartOf(F, hF, hStk, W, wW, hwW))

/-- At the scheme chart of a local presentation, the derived dual of `E` restricted
to the big flat slice over the chart is the derived pullback, along the slice chart
morphism, of the sheaf dual of the presentation transported to the etale slice. -/
@[blueprint "HodgeAtoms.restrictedDualComplex_iso_pullback_presentationDual"]
theorem restrictedDualComplex_iso_pullback_presentationDual
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    {W : Scheme.{0}}
    (wW : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X)
    (hwW : IsRepresentableWith (HoldsViaSome @Etale) wW)
    (hVi : IsDeligneMumford (schemeStack W))
    [hDerW : HasDerivedCategory.{1} (SheafOfModules.{1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack W).toSchPseudofunctor)))]
    (Pres : CochainComplex (SheafOfModules.{1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack W).toSchPseudofunctor))) ℤ)
    (hPzero : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → Limits.IsZero (Pres.X n))
    (hPflf : ∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) (Pres.X n))
    (ι : Nonempty ((dmStackDerivedPullback wW hDM hVi).1 E ≅
      (DerivedCategory.Q (C := SheafOfModules.{1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack W).toSchPseudofunctor)))).obj Pres))
    (chartMap : v.geometric.L.obj
        ((presheafToSheaf (etaleTopology (sliceExtension F)) (Type 1)).obj
          (yoneda.obj (AchartOf(F, hF, hStk, W, wW, hwW)).object)) ⟶
      (presheafToSheaf FlatTopology(F, site) (Type 1)).obj
        (yoneda.obj (qAOf(F, hF, hStk, W, wW, hwW))))
    (datA : ChartSliceData (structureSheafCommRing (sliceExtension F)) (FlatRing(site)) v
      (AchartOf(F, hF, hStk, W, wW, hwW)).object
      (qAOf(F, hF, hStk, W, wW, hwW)) chartMap) :
    letI := normalChartSliceModules_isEquivalence_general hDM (UetOf(F, hF, hStk, W, wW, hwW))
    letI : HasDerivedCategory.{1} (SheafOfModules.{1}
        (ringCatSheaf (EtaleRing(F, hF, hStk).over (UetOf(F, hF, hStk, W, wW, hwW))))) := by
      letI := derivedSheafLocallySmall
        (ringCatSheaf (EtaleRing(F, hF, hStk).over (UetOf(F, hF, hStk, W, wW, hwW))))
      exact MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    letI := derivedSheafLocallySmall
      ((ringCatSheaf (FlatRing(site))).over (qAOf(F, hF, hStk, W, wW, hwW)))
    letI instQ : HasDerivedCategory.{1} (SheafOfModules.{1}
        ((ringCatSheaf (FlatRing(site))).over (qAOf(F, hF, hStk, W, wW, hwW)))) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    letI : HasDerivedCategory.{1} (SheafOfModules.{1}
        (ringCatSheaf (FlatRing(site).over (qAOf(F, hF, hStk, W, wW, hwW))))) :=
      instQ
    letI : PreservesFiniteLimits
        (SheafOfModules.overFunctor.{1} (ringCatSheaf (FlatRing(site)))
          (qAOf(F, hF, hStk, W, wW, hwW))) :=
      (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site)))
        (qAOf(F, hF, hStk, W, wW, hwW))).1.1
    letI : PreservesFiniteColimits
        (SheafOfModules.overFunctor.{1} (ringCatSheaf (FlatRing(site)))
          (qAOf(F, hF, hStk, W, wW, hwW))) :=
      (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site)))
        (qAOf(F, hF, hStk, W, wW, hwW))).1.2
    letI : (SheafOfModules.overFunctor.{1} (ringCatSheaf (FlatRing(site)))
        (qAOf(F, hF, hStk, W, wW, hwW))).Additive :=
      { map_add := by intros; rfl }
    Nonempty ((SheafOfModules.overFunctor.{1} (ringCatSheaf (FlatRing(site)))
        (qAOf(F, hF, hStk, W, wW, hwW))).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hDM v
          (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)) ≅
      (Sheaf.ringedToposTotalLeftPullback
          (EtaleRing(F, hF, hStk).over (UetOf(F, hF, hStk, W, wW, hwW)))
          (FlatRing(site).over (qAOf(F, hF, hStk, W, wW, hwW))) datA.vA).obj
        (DerivedCategory.Q.obj
          ((sheafCochainDual (EtaleRing(F, hF, hStk).over (UetOf(F, hF, hStk, W, wW, hwW)))).obj
            (op (((normalChartSliceModules hDM (UetOf(F, hF, hStk, W, wW, hwW))).asEquivalence.inverse.mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Pres))))) := by
  classical
  haveI := normalChartSliceModules_isEquivalence_general hDM (UetOf(F, hF, hStk, W, wW, hwW))
  let Uet : AlgebraicSpaceEtaleObject (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor :=
    UetOf(F, hF, hStk, W, wW, hwW)
  let qA : AsSmall.{1} F.CoGrothendieck := qAOf(F, hF, hStk, W, wW, hwW)
  let R_U := EtaleRing(F, hF, hStk).over Uet
  let R_Q := FlatRing(site).over qA
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R_U)) := by
    letI := derivedSheafLocallySmall (ringCatSheaf R_U)
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over qA)
  letI instQ : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over qA)) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R_Q)) :=
    instQ
  letI : PreservesFiniteLimits
      (SheafOfModules.overFunctor.{1} (ringCatSheaf (FlatRing(site))) qA) :=
    (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) qA).1.1
  letI : PreservesFiniteColimits
      (SheafOfModules.overFunctor.{1} (ringCatSheaf (FlatRing(site))) qA) :=
    (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) qA).1.2
  letI : (SheafOfModules.overFunctor.{1} (ringCatSheaf (FlatRing(site))) qA).Additive :=
    { map_add := by intros; rfl }
  let P_U : CochainComplex (SheafOfModules.{1} (ringCatSheaf R_U)) ℤ :=
    ((normalChartSliceModules hDM Uet).asEquivalence.inverse.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Pres
  have hP_Uz : ∀ i : ℤ, i < -1 ∨ 0 < i → Limits.IsZero (P_U.X i) := by
    intro i hi
    change Limits.IsZero ((normalChartSliceModules hDM Uet).asEquivalence.inverse.obj (Pres.X i))
    exact Functor.map_isZero _ (hPzero i (by omega) (by omega))
  have hP_Uflf : ∀ i : ℤ, -1 ≤ i → i ≤ 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R_U) (P_U.X i) := by
    intro i hi1 hi0
    exact normalChartSliceModules_inverse_isFiniteLocallyFree hDM Uet (Pres.X i)
      (hPflf i (by omega))
  letI : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace Uet.V).toSchPseudofunctor))) := hDerW
  have ιU : Nonempty ((Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) R_U datA.rEt).obj E ≅
      (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf R_U))).obj P_U) :=
    slicePullback_iso_of_chartPresentation hDM E Uet hVi Pres ι.some datA.rEt datA.hModuleEt
  obtain ⟨eSlice, _heSlice⟩ := derivedDual_sliceComparison Uet qA EtaleRing(F, hF, hStk)
    FlatRing(site) v datA.rEt datA.rFl datA.vA datA.square
    ⟨datA.hModuleEt⟩ ⟨datA.hModuleFl⟩ datA.eFl datA.hStructFl
  obtain ⟨_b₀fl, _hb₀fl, _mFl, aFl, _haFl, _hagreeFl⟩ :=
    derivedSliceTotalLeftPullback_monoidalIso qA FlatRing(site) datA.rFl datA.eFl datA.hStructFl
  have hconv : Nonempty ((DmStackDualComplex F hF hStk site hDM v
        (derivedSheafMonoidalClosedData FlatRing(site))).obj (op E) ≅
      letI := derived_monoidal_structure FlatRing(site)
      letI := (derivedSheafMonoidalClosed FlatRing(site)).some
      (((Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) FlatRing(site) v).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op E))) := by
    refine ⟨?_⟩
    letI := derived_monoidal_structure FlatRing(site)
    let P := (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk)
      FlatRing(site) v).obj E
    let adjData := letI := derivedSheafMonoidalClosedData (FlatRing(site))
      ihom.adjunction P
    let adjSome := letI := (derivedSheafMonoidalClosed (FlatRing(site))).some
      ihom.adjunction P
    exact (adjData.rightAdjointUniq adjSome).app (𝟙_ _)
  have hslice : Nonempty ((SheafOfModules.overFunctor.{1}
        (ringCatSheaf (FlatRing(site))) qA).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hDM v
          (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)) ≅
      letI := derived_monoidal_structure R_Q
      letI := (derivedSheafMonoidalClosed R_Q).some
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory.{1}
        (SheafOfModules.{1} (ringCatSheaf R_Q))))).obj
        (op ((Sheaf.ringedToposTotalLeftPullback R_U R_Q datA.vA).obj
          (DerivedCategory.Q.obj P_U)))) := by
    refine ⟨?_⟩
    letI := derived_monoidal_structure FlatRing(site)
    letI := (derivedSheafMonoidalClosed FlatRing(site)).some
    letI := derived_monoidal_structure R_Q
    letI := (derivedSheafMonoidalClosed R_Q).some
    exact ((SheafOfModules.overFunctor (ringCatSheaf FlatRing(site)) qA).mapDerivedCategory.mapIso
        hconv.some) ≪≫
      (aFl.symm.app _) ≪≫
      (eSlice.app (op E)) ≪≫
      (((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory.{1}
        (SheafOfModules.{1} (ringCatSheaf R_Q))))).mapIso
          (((Sheaf.ringedToposTotalLeftPullback R_U R_Q datA.vA).mapIso ιU.some).symm.op))
  have hbridge :
      letI := derived_monoidal_structure R_Q
      (letI := (derivedSheafMonoidalClosed R_Q).some
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory.{1}
        (SheafOfModules.{1} (ringCatSheaf R_Q))))).obj
        (op ((Sheaf.ringedToposTotalLeftPullback R_U R_Q datA.vA).obj
          (DerivedCategory.Q.obj P_U)))) ≅
      (letI : MonoidalClosed (DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R_Q))) :=
        derivedSheafMonoidalClosedData R_Q
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory.{1}
        (SheafOfModules.{1} (ringCatSheaf R_Q))))).obj
        (op ((Sheaf.ringedToposTotalLeftPullback R_U R_Q datA.vA).obj
          (DerivedCategory.Q.obj P_U)))) := by
    letI := derived_monoidal_structure R_Q
    let P := (Sheaf.ringedToposTotalLeftPullback R_U R_Q datA.vA).obj (DerivedCategory.Q.obj P_U)
    let adjData := letI : MonoidalClosed (DerivedCategory.{1}
          (SheafOfModules.{1} (ringCatSheaf R_Q))) := derivedSheafMonoidalClosedData R_Q
      ihom.adjunction P
    let adjSome := letI := (derivedSheafMonoidalClosed R_Q).some
      ihom.adjunction P
    exact (adjSome.rightAdjointUniq adjData).app (𝟙_ _)
  obtain ⟨hB⟩ := totalLeftPullback_derivedDual_of_bounded_finite_locally_free
    R_U R_Q datA.vA P_U (-1) 0 hP_Uz hP_Uflf
  have hC := derivedSheafDual_of_bounded_finite_locally_free R_U P_U (-1) 0 hP_Uz hP_Uflf
  exact ⟨hslice.some ≪≫ hbridge ≪≫ hB.symm ≪≫
    (Sheaf.ringedToposTotalLeftPullback R_U R_Q datA.vA).mapIso hC⟩

end HodgeAtoms
