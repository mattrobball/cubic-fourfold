module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.exact_pullback_cochain_comparison
import TauCeti.Algebra.Homology.HomotopyCategory.Functor
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- A relative perfect obstruction theory restricts along a representable open immersion: the
termwise étale pullback of its resolution is a relative perfect obstruction theory of the
restricted morphism, compatible with the original one under base change and on the level of the
resolutions. No constant rank is assumed. -/
@[blueprint "open_restriction_obstruction_theory_termwise"]
theorem openRestriction_obstructionTheory_termwise
    {X U B : StackOver (Spec (CommRingCat.of ℂ))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (j : StackOver.Hom U X) (hU : IsSeparatedDMFiniteType U)
    (openImmersion : representableOpenImmersion X.X.toSchPseudofunctor
      U.X.toSchPseudofunctor j.left) :
    let pU : StackOver.Hom U B := show U.toOver ⟶ B.toOver from j ≫ p
    let e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
        pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X) :=
      (Bicategory.rightUnitor (a := U.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor)
        (j.left.vcomp p.left)).symm
    let F := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing U.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing U.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).choose
    ∃ EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1,
      EU.resolution = (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ∧
      E.IsBaseChangeCompatible EU j.left (𝟙 B.X) e ∧
      ∃ eTerm : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ EU.resolution,
        (Sheaf.ringedToposPullbackCochainComparison
            (structureSheafCommRing X.X.toSchPseudofunctor)
            (structureSheafCommRing U.X.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).app E.resolution ≫
          DerivedCategory.Q.map eTerm.hom ≫ EU.morphism =
        (dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫
          (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1 p.left pU.left j.left (𝟙 B.X) e
            E.presentation EU.presentation).val := by
  intro pU e _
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
  let comparison : (dmStackDerivedPullback j.left hX.1 hU.1).obj (DerivedCategory.Q.obj E.resolution) ≅
      DerivedCategory.Q.obj resU :=
    (eF.symm.app (DerivedCategory.Q.obj E.resolution)) ≪≫
      P.mapDerivedCategoryFactors.app E.resolution
  let presU : RelativeDmCotangentPresentation pU.left :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hU.1 hB.1 E.presentation.base
  have hCotIso : IsIso (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
      p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val :=
    relativeDmCotangent_etale_isIso hX.1 hU.1 hB.1 p.left j.left hj_etale E.presentation presU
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
  have := etaleSite_hasPullbacks X.X.toSchPseudofunctor
  have hLF_m1 : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing U.X.toSchPseudofunctor))
      (resU.X (-1)) :=
    modulePullback_preserves_isFiniteLocallyFree φ E.finiteLocallyFreeMinusOne
  have hLF_0 : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing U.X.toSchPseudofunctor))
      (resU.X 0) :=
    modulePullback_preserves_isFiniteLocallyFree φ E.finiteLocallyFreeZero
  let morU : DerivedCategory.Q.obj resU ⟶ presU.cotangentObject hU.1 hB.1 :=
    comparison.inv ≫
      (dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫
      (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
        p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val
  have hterm : (Sheaf.ringedToposPullbackCochainComparison
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing U.X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).app E.resolution ≫
      DerivedCategory.Q.map (𝟙 resU) ≫ morU =
      (dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫
        (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
          p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val := by
    have : (P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose_spec.2
    have hcomp : (Sheaf.ringedToposPullbackCochainComparison
          (structureSheafCommRing X.X.toSchPseudofunctor)
          (structureSheafCommRing U.X.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).app E.resolution ≫ comparison.inv
        = 𝟙 ((dmStackDerivedPullback j.left hX.1 hU.1).obj
            (DerivedCategory.Q.obj E.resolution)) :=
      ringedToposPullbackCochainComparison_exact
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing U.X.toSchPseudofunctor) φ eF rfl E.resolution
    exact comp_cancel_middle _ comparison.inv hcomp _
      (CategoryTheory.Functor.map_id DerivedCategory.Q resU)
      ((dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫
        (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1
          p.left pU.left j.left (𝟙 B.X) e E.presentation presU).val)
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
  exact ⟨EU, rfl, ⟨comparison, Iso.hom_inv_id_assoc comparison _⟩, Iso.refl _, hterm⟩

/-- A relative perfect obstruction theory restricts along a representable open immersion:
the pulled-back resolution, compared through exactness of étale module pullback, is a relative
perfect obstruction theory of the restricted morphism with the same ranks. It is compatible
with the original one under base change, and also on the level of the resolutions. -/
theorem openRestriction_obstructionTheory
    {X U B : StackOver (Spec (CommRingCat.of ℂ))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (r₁ r₀ : ℕ)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) (hR : E.HasRanks r₁ r₀)
    (j : StackOver.Hom U X) (hU : IsSeparatedDMFiniteType U)
    (openImmersion : representableOpenImmersion X.X.toSchPseudofunctor
      U.X.toSchPseudofunctor j.left) :
    let pU : StackOver.Hom U B := show U.toOver ⟶ B.toOver from j ≫ p
    let e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
        pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X) :=
      (Bicategory.rightUnitor (a := U.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor)
        (j.left.vcomp p.left)).symm
    let F := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing U.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing U.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).choose
    ∃ EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1,
      EU.HasRanks r₁ r₀ ∧ E.IsBaseChangeCompatible EU j.left (𝟙 B.X) e ∧
      ∃ eTerm : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ EU.resolution,
        (Sheaf.ringedToposPullbackCochainComparison
            (structureSheafCommRing X.X.toSchPseudofunctor)
            (structureSheafCommRing U.X.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).app E.resolution ≫
          DerivedCategory.Q.map eTerm.hom ≫ EU.morphism =
        (dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫
          (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1 p.left pU.left j.left (𝟙 B.X) e
            E.presentation EU.presentation).val := by
  intro pU e _
  have hj_etale : IsRepresentableWith (HoldsViaSome @Etale) j.left := by
    refine ⟨openImmersion.1, openImmersion.2.1, fun T t => ?_⟩
    obtain ⟨R, U₀, eU, hOpen⟩ := openImmersion.2.2 T t
    refine ⟨R, ⟨U₀, eU.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso eU.inv⟩, ?_⟩
    have : IsOpenImmersion (yoneda.preimage (eU.inv ≫ R.toBase)) := hOpen
    change Etale (yoneda.preimage (eU.inv ≫ R.toBase))
    infer_instance
  obtain ⟨EU, hres, hcompat, eTerm, hterm⟩ :=
    openRestriction_obstructionTheory_termwise hX hB p E j hU openImmersion
  refine ⟨EU, ⟨?_, ?_⟩, hcompat, eTerm, hterm⟩
  · rw [hres]
    exact (etale_modulePullback_preserves_rank_and_finiteLocallyFree
      hX.1 hU.1 j.left hj_etale (E.resolution.X (-1)) r₁ hR.1).1
  · rw [hres]
    exact (etale_modulePullback_preserves_rank_and_finiteLocallyFree
      hX.1 hU.1 j.left hj_etale (E.resolution.X 0) r₀ hR.2).1

end HodgeAtoms.Stack
