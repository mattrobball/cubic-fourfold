module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.cech_affine_cover_intersections_qc_acyclic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.site_cech_comparison_is_iso_of_acyclic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.site_cech_comparison_naturality_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.site_cech_comparison_resolution_formula
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasExt.standard siteCechTotalComplexShape

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1000000

local notation "SiteCat" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))

local notation "J" X => (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
local notation "R" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (J X) RingCat)

open HomologicalComplex

/-- On the small étale site of a separated algebraic space over an affine base, the
intersections of an affine étale cover are affine and acyclic for quasi-coherent coefficients.
The comparison is constructed on this site: the two canonical augmentations into the total
complex of an injective resolution characterize an isomorphism from Čech to derived
cohomology, natural in the coefficients and compatible with cover refinements.
The augmentation composite gives the same map for every injective resolution. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.cech_affine_cover_cohomology"]
theorem cech_affine_cover_cohomology
    (T : Scheme.{u}) [IsAffine T] (X : AlgSpace.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj T) (hg : HodgeAtoms.Stack.IsSeparatedHom g.hom) :
    let C := SiteCat X
    let K := J X
    letI : HasSheafify K AddCommGrpCat.{u + 1} := by infer_instance
    letI : HasGlobalSectionsFunctor K AddCommGrpCat.{u + 1} := by infer_instance
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    let incl : C ⥤ WithTerminal C := WithTerminal.incl
    let U := fun (V : FormalCoproduct.{u + 1} C) => incl.obj ∘ V.obj
    let A := fun (V : FormalCoproduct.{u + 1} C) =>
      K.CoversTop V.obj ∧ ∀ i, IsAffine (V.obj i).U
    let underlying : SheafOfModules.{u + 1} (R X) ⥤ Sheaf K AddCommGrpCat.{u + 1} :=
      SheafOfModules.toSheaf (R X)
    let QC := fun (F : SheafOfModules.{u + 1} (R X)) =>
      (SheafOfModules.isQuasicoherent (R X)) F
    ∃ (hproducts : HasFiniteProducts (WithTerminal C)),
    letI := hproducts
    let P : Sheaf K AddCommGrpCat.{u + 1} ⥤ (WithTerminal C)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
      siteCechPresheaf
    let Cech := fun V => P ⋙ cechComplexFunctor (U V)
    let comparison := fun (V : FormalCoproduct.{u + 1} C) (hV : A V)
        (F : SheafOfModules.{u + 1} (R X)) n =>
      AddCommGrpCat.ofHom (siteCechToSheafCohomology.{u + 1, 0} V.obj hV.1 (underlying.obj F) n)
    (∀ (V : FormalCoproduct.{u + 1} C), A V →
        ∀ (p : ℕ) (t : Fin (p + 1) → V.I),
          ∃ Y : C, Nonempty (incl.obj Y ≅ ∏ᶜ (U V ∘ t)) ∧
            IsAffine Y.U ∧ ∀ (F : SheafOfModules.{u + 1} (R X)), QC F →
              ∀ q : ℕ, 0 < q → Subsingleton (Sheaf.H ((underlying.obj F).over Y) q)) ∧
    (∀ (V : FormalCoproduct.{u + 1} C) (hV : A V)
        (F : SheafOfModules.{u + 1} (R X)), QC F → ∀ n, IsIso (comparison V hV F n)) ∧
      (∀ (V : FormalCoproduct.{u + 1} C) (hV : A V)
          {F G : SheafOfModules.{u + 1} (R X)} (hF : QC F) (hG : QC G)
          (f : F ⟶ G) (n : ℕ),
        homologyMap ((Cech V).map (underlying.map f)) n ≫ comparison V hV G n =
          comparison V hV F n ≫ (Sheaf.functorH K n).map (underlying.map f)) ∧
      (∀ (V W : FormalCoproduct.{u + 1} C) (hV : A V) (hW : A W)
          (r : W ⟶ V) (F : SheafOfModules.{u + 1} (R X)) (hF : QC F),
        let P_F := P.obj (underlying.obj F)
        ∃ rF : (Cech V).obj (underlying.obj F) ⟶ (Cech W).obj (underlying.obj F),
          (∀ (p : ℕ) (t : Fin (p + 1) → W.I),
            rF.f p ≫ Limits.Pi.π _ t =
              Limits.Pi.π _ (r.f ∘ t) ≫ P_F.map
                (Limits.Pi.map (fun j => incl.map (r.φ (t j)))).op) ∧
          (∀ n : ℕ, homologyMap rF n ≫ comparison W hW F n =
            comparison V hV F n)) ∧
      (∀ (V : FormalCoproduct.{u + 1} C) (hV : A V)
          (F : SheafOfModules.{u + 1} (R X)), QC F →
          ∀ (I : InjectiveResolution (underlying.obj F)) (n : ℕ),
        let aug := siteCechTotalAugmentations.{u + 1} V.obj hV.1 (underlying.obj F) I
        let a := aug.choose
        let b := aug.choose_spec.choose
        letI : QuasiIso a := aug.choose_spec.choose_spec.2.2
        let Z := (constantSheaf K AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))
        let eExt := I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) n
        let eExtAdd : (I.linearCoyonedaComplex ℤ Z).homology n ≃+
            Sheaf.H (underlying.obj F) n :=
          { toEquiv := eExt.toEquiv
            map_add' := eExt.map_add }
        comparison V hV F n =
          homologyMap b n ≫ (asIso (homologyMap a n)).inv ≫
            (siteGlobalSectionsHomologyIso.{0} I.cocomplex n).hom ≫
                eExtAdd.toAddCommGrpIso.hom) := by
  let hproducts : HasFiniteProducts (WithTerminal (SiteCat X)) :=
    HodgeAtoms.Stack.schemeObjectSite_withTerminal_hasFiniteProducts X
  letI := hproducts
  have hAcyclic := HodgeAtoms.Stack.cechAffineCoverIntersectionsQCAcyclic
    T X g hg hproducts
  have hIsIso : ∀ (V : FormalCoproduct.{u + 1} (SiteCat X))
      (hV : (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor).CoversTop V.obj ∧
        ∀ i, IsAffine (V.obj i).U)
      (F : SheafOfModules.{u + 1} (R X)), (SheafOfModules.isQuasicoherent (R X)) F → ∀ n,
        IsIso (AddCommGrpCat.ofHom
          (siteCechToSheafCohomology.{u + 1, 0} V.obj hV.1
            ((SheafOfModules.toSheaf (R X)).obj F) n)) := by
    intro V hV F hF n
    refine HodgeAtoms.Stack.siteCechComparisonIsIsoOfAcyclic T X g hg F hF ?_ V hV n
    refine fun V' hV' p t => ?_
    obtain ⟨Y, hIso, hAff, hVan⟩ := hAcyclic V' hV' p t
    exact ⟨Y, hIso, hAff, hVan F hF⟩
  haveI : HasExt.{u + 1} (Sheaf (J X) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  have hGeneric := HodgeAtoms.Stack.siteCechComparisonNaturalityRefinement.{0}
    (SiteCat X) (J X)
  have hResolutionFormula := fun (V : FormalCoproduct.{u + 1} (SiteCat X))
      (hV : (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor).CoversTop V.obj ∧
        ∀ i, IsAffine (V.obj i).U)
      (F : SheafOfModules.{u + 1} (R X))
      (_ : (SheafOfModules.isQuasicoherent (R X)) F)
      (I : InjectiveResolution ((SheafOfModules.toSheaf (R X)).obj F)) (n : ℕ) =>
    HodgeAtoms.Stack.siteCechComparisonResolutionFormula.{0} V.obj hV.1
      ((SheafOfModules.toSheaf (R X)).obj F) I n
  exact ⟨hproducts, hAcyclic, hIsIso,
    fun V hV F G _hF _hG f n =>
      hGeneric.1 V hV.1 ((SheafOfModules.toSheaf (R X)).map f) n,
    fun V W hV hW r F _hF =>
      hGeneric.2 V W hV.1 hW.1 r ((SheafOfModules.toSheaf (R X)).obj F),
    hResolutionFormula⟩

end HodgeAtoms.Stack
