module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.open_restriction_relative_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.open_restriction_locally_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.open_restriction_embedding_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.etale_any_cell

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X


theorem exists_pullbackTheory_of_openImmersion
    {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : DM X) (hU : DM U)
    (hB : SmoothAlgebraicStackOfDimension B b) (j : StackOver.Hom U X)
    (openImmersion : representableOpenImmersion X.X.toSchPseudofunctor
      U.X.toSchPseudofunctor j.left)
    (p : StackOver.Hom X B) (pU : StackOver.Hom U B)
    (e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (witness : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) :
    ∃ EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1,
      E.IsBaseChangeCompatible EU j.left (𝟙 B.X) e ∧
      (let F := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1); letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).choose; ∃ (eTerm : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ EU.resolution), (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).app E.resolution ≫ DerivedCategory.Q.map eTerm.hom ≫ EU.morphism = (dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫ (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1 p.left pU.left j.left (𝟙 B.X) e E.presentation EU.presentation).val) := by
  have hj_etale : IsRepresentableWith (HoldsViaSome @Etale) j.left := by
    refine ⟨openImmersion.1, openImmersion.2.1, fun T t => ?_⟩
    obtain ⟨R, U₀, eU, hOpen⟩ := openImmersion.2.2 T t
    refine ⟨R, ⟨U₀, eU.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso eU.inv⟩, ?_⟩
    have : IsOpenImmersion (yoneda.preimage (eU.inv ≫ R.toBase)) := hOpen
    change Etale (yoneda.preimage (eU.inv ≫ R.toBase))
    infer_instance
  have hj_flat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) j.left := by
    refine ⟨openImmersion.1, openImmersion.2.1, fun T t => ?_⟩
    obtain ⟨R, U₀, eU, hOpen⟩ := openImmersion.2.2 T t
    refine ⟨R, ⟨U₀, eU.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso eU.inv⟩, ?_⟩
    have : IsOpenImmersion (yoneda.preimage (eU.inv ≫ R.toBase)) := hOpen
    change AlgebraicGeometry.Flat (yoneda.preimage (eU.inv ≫ R.toBase))
    infer_instance
  let ModX := SheafOfModules.{1}
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
  let ModU := SheafOfModules.{1}
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing U.X.toSchPseudofunctor))
  let φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing U.X.toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism j.left hX.1 hU.1
  let P : ModX ⥤ ModU := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
    (structureSheafCommRing U.X.toSchPseudofunctor) φ
  let α := (sheafCompose (etaleTopology U.X.toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{1}
      (etaleTopology U.X.toSchPseudofunctor)).inv.app
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing U.X.toSchPseudofunctor))
  have : (PresheafOfModules.pushforward.{1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  have : (SheafOfModules.pushforward.{1} (F := 𝟭 _)
      (J := etaleTopology U.X.toSchPseudofunctor)
      (K := etaleTopology U.X.toSchPseudofunctor) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{1}
      (F := 𝟭 _) (J := etaleTopology U.X.toSchPseudofunctor)
      (K := etaleTopology U.X.toSchPseudofunctor) α).isRightAdjoint
  have : P.Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ)
  have hFlatRing := representableFlat_induces_ringedToposFlat j.left hX.1 hU.1 hj_flat
  have hExact := (Sheaf.modulePullback_preserves_flat
    (structureSheafCommRing X.X.toSchPseudofunctor)
    (structureSheafCommRing U.X.toSchPseudofunctor) φ).2 hFlatRing
  have : Limits.PreservesFiniteLimits P := hExact.1
  have : Limits.PreservesFiniteColimits P := hExact.2
  have hLiftIso := (Sheaf.ringedToposTotalLeftPullback_structures _ _ φ).2.2.choose
  let eF : P.mapDerivedCategory ≅ dmStackDerivedPullback j.left hX.1 hU.1 :=
    @asIso _ _ _ _ _ hLiftIso
  let resU := (P.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution
  have hCmp : IsIso ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing U.X.toSchPseudofunctor) φ).app E.resolution) := by
    have hGE := E.boundedBelow
    have hLE := E.boundedAbove
    refine boundedFiniteLocallyFreeCochainComparisonIso.{1} _ _ _ _ (-1) 0 ?_ ?_
    · rintro n (hn | hn)
      · exact E.resolution.isZero_of_isStrictlyGE (-1) n hn
      · exact E.resolution.isZero_of_isStrictlyLE 0 n hn
    · intro n h₁ h₂
      obtain rfl | rfl : n = -1 ∨ n = 0 := by omega
      · exact E.finiteLocallyFreeMinusOne
      · exact E.finiteLocallyFreeZero
  let comparison : (dmStackDerivedPullback j.left hX.1 hU.1).obj (DerivedCategory.Q.obj E.resolution) ≅
      DerivedCategory.Q.obj resU :=
    @asIso _ _ _ _ ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing U.X.toSchPseudofunctor) φ).app E.resolution) hCmp
  let presU : RelativeDmCotangentPresentation pU.left :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hU.1 hB.1 E.presentation.base
  have hCotIso : IsIso (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
      p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val :=
    etaleCotangent_isIso_anyCell hX.1 hU.1 hB.1 p.left pU.left j.left hj_etale e _ _
  have hH : ∀ n : ℤ,
      Nonempty (dmStackDerivedPullback j.left hX.1 hU.1 ⋙ DerivedCategory.homologyFunctor ModU n ≅
        DerivedCategory.homologyFunctor ModX n ⋙ P) := by
    intro n
    let η : DerivedCategory.Q ⋙ (P.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor ModU n) ≅
        DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor ModX n ⋙ P) :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight P.mapDerivedCategoryFactors _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (P.mapHomologicalComplex (ComplexShape.up ℤ))
          (DerivedCategory.homologyFunctorFactors ModU n) ≪≫
        Functor.mapHomologicalComplexCompHomologyFunctorIso P (ComplexShape.up ℤ) n ≪≫
        Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors ModX n).symm P ≪≫
        Functor.associator _ _ _
    let eHom : P.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor ModU n ≅
        DerivedCategory.homologyFunctor ModX n ⋙ P :=
      Localization.liftNatIso DerivedCategory.Q
        (HomologicalComplex.quasiIso ModX (ComplexShape.up ℤ))
        (DerivedCategory.Q ⋙ (P.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor ModU n))
        (DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor ModX n ⋙ P))
        (P.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor ModU n)
        (DerivedCategory.homologyFunctor ModX n ⋙ P) η
    exact ⟨Functor.isoWhiskerRight eF.symm _ ≪≫ eHom⟩
  have hPull_m1 := etale_modulePullback_preserves_rank_and_finiteLocallyFree
    hX.1 hU.1 j.left hj_etale (E.resolution.X (-1)) r₁ witness.geometry.ranks.1
  have hPull_0 := etale_modulePullback_preserves_rank_and_finiteLocallyFree
    hX.1 hU.1 j.left hj_etale (E.resolution.X 0) r₀ witness.geometry.ranks.2
  have hLF_m1 : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing U.X.toSchPseudofunctor))
      (resU.X (-1)) := hPull_m1.2
  have hLF_0 : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing U.X.toSchPseudofunctor))
      (resU.X 0) := hPull_0.2
  let morU : DerivedCategory.Q.obj resU ⟶ presU.cotangentObject hU.1 hB.1 :=
    comparison.inv ≫
      (dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫
      (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
        p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val
  have hIsoH0 : IsIso ((DerivedCategory.homologyFunctor ModU 0).map morU) := by
    have hm : (DerivedCategory.homologyFunctor ModU 0).map morU =
        (DerivedCategory.homologyFunctor ModU 0).map comparison.inv ≫
        (DerivedCategory.homologyFunctor ModU 0).map
          ((dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism) ≫
        (DerivedCategory.homologyFunctor ModU 0).map
          (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
            p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val :=
      ((DerivedCategory.homologyFunctor ModU 0).map_comp _ _).trans
        (congrArg (_ ≫ ·) ((DerivedCategory.homologyFunctor ModU 0).map_comp _ _))
    rw [hm]
    have h1 : IsIso ((DerivedCategory.homologyFunctor ModU 0).map comparison.inv) :=
      ((DerivedCategory.homologyFunctor ModU 0).mapIso comparison).isIso_inv
    have h2 : IsIso ((DerivedCategory.homologyFunctor ModU 0).map
        ((dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism)) := by
      obtain ⟨e0⟩ := hH 0
      have hnat := e0.hom.naturality E.morphism
      have hfac : (DerivedCategory.homologyFunctor ModU 0).map
            ((dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism) =
          e0.hom.app _ ≫ P.map ((DerivedCategory.homologyFunctor ModX 0).map E.morphism) ≫
            e0.inv.app _ :=
        (Category.comp_id _).symm.trans <|
          (congrArg (_ ≫ ·) (e0.hom_inv_id_app _).symm).trans <|
            (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) hnat).trans (Category.assoc _ _ _)
      rw [hfac]
      have : IsIso ((DerivedCategory.homologyFunctor ModX 0).map E.morphism) := E.isoH0
      infer_instance
    have h3 : IsIso ((DerivedCategory.homologyFunctor ModU 0).map
        (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
          p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val) := by
      have : IsIso (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
          p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val := hCotIso
      exact (DerivedCategory.homologyFunctor ModU 0).map_isIso _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3)
  have hEpiHm1 : Epi ((DerivedCategory.homologyFunctor ModU (-1)).map morU) := by
    have hm : (DerivedCategory.homologyFunctor ModU (-1)).map morU =
        (DerivedCategory.homologyFunctor ModU (-1)).map comparison.inv ≫
        (DerivedCategory.homologyFunctor ModU (-1)).map
          ((dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism) ≫
        (DerivedCategory.homologyFunctor ModU (-1)).map
          (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
            p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val :=
      ((DerivedCategory.homologyFunctor ModU (-1)).map_comp _ _).trans
        (congrArg (_ ≫ ·) ((DerivedCategory.homologyFunctor ModU (-1)).map_comp _ _))
    rw [hm]
    have h1_iso : IsIso ((DerivedCategory.homologyFunctor ModU (-1)).map comparison.inv) :=
      ((DerivedCategory.homologyFunctor ModU (-1)).mapIso comparison).isIso_inv
    have h1 : Epi ((DerivedCategory.homologyFunctor ModU (-1)).map comparison.inv) :=
      @IsIso.epi_of_iso _ _ _ _ _ h1_iso
    have h2 : Epi ((DerivedCategory.homologyFunctor ModU (-1)).map
        ((dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism)) := by
      obtain ⟨em1⟩ := hH (-1)
      have hnat := em1.hom.naturality E.morphism
      have hfac : (DerivedCategory.homologyFunctor ModU (-1)).map
            ((dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism) =
          em1.hom.app _ ≫ P.map ((DerivedCategory.homologyFunctor ModX (-1)).map E.morphism) ≫
            em1.inv.app _ :=
        (Category.comp_id _).symm.trans <|
          (congrArg (_ ≫ ·) (em1.hom_inv_id_app _).symm).trans <|
            (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) hnat).trans (Category.assoc _ _ _)
      rw [hfac]
      have : Epi ((DerivedCategory.homologyFunctor ModX (-1)).map E.morphism) := E.epiHMinus1
      infer_instance
    have h3_iso : IsIso ((DerivedCategory.homologyFunctor ModU (-1)).map
        (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
          p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val) := by
      have : IsIso (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
          p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val := hCotIso
      exact (DerivedCategory.homologyFunctor ModU (-1)).map_isIso _
    have h3 : Epi ((DerivedCategory.homologyFunctor ModU (-1)).map
        (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
          p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val) :=
      @IsIso.epi_of_iso _ _ _ _ _ h3_iso
    exact ⟨fun {Z} u v huv =>
      have h_1 := h1.left_cancellation _ _
        ((Category.assoc _ _ _).symm.trans (huv.trans (Category.assoc _ _ _)))
      have h_2 := h2.left_cancellation _ _
        ((Category.assoc _ _ _).symm.trans (h_1.trans (Category.assoc _ _ _)))
      h3.left_cancellation _ _ h_2⟩
  let EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1 := {
    presentation := presU
    resolution := resU
    boundedBelow := (CochainComplex.isStrictlyGE_iff resU (-1)).2 fun i hi =>
      P.map_isZero ((CochainComplex.isStrictlyGE_iff E.resolution (-1)).1 E.boundedBelow i hi)
    boundedAbove := (CochainComplex.isStrictlyLE_iff resU 0).2 fun i hi =>
      P.map_isZero ((CochainComplex.isStrictlyLE_iff E.resolution 0).1 E.boundedAbove i hi)
    finiteLocallyFreeMinusOne := hLF_m1
    finiteLocallyFreeZero := hLF_0
    morphism := morU
    isoH0 := hIsoH0
    epiHMinus1 := hEpiHm1 }
  exact ⟨EU, ⟨comparison, Iso.hom_inv_id_assoc comparison _⟩, Iso.refl _, by
    refine (congrArg (fun m => comparison.hom ≫ m ≫ morU) (DerivedCategory.Q.map_id resU)).trans ?_
    exact (congrArg (comparison.hom ≫ ·) (Category.id_comp morU)).trans
      (Iso.hom_inv_id_assoc comparison _)⟩

end HodgeAtoms.Stack
