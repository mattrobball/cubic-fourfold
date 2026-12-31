module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_h1_vanish
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations
import StacksFrontier.Algebra.Homology.AdjunctionCounitHomology
public import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.DerivedAdjunction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.HomologyComparisonCriteria
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.SectionwiseHomology
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ModuleCohomologyOverObjectVanishing
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EvaluationConservative
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_qcoherent_locality
import TauCeti.Algebra.Homology.DerivedCategory.KInjective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open Stacks.Cohomology.HypercohomologyEdge
open Stacks.Cohomology.HypercohomologyEdge.HomologyComparison

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

/-- The homology comparison for a functor naturally isomorphic to another is invertible as
soon as it is for the first. -/
theorem etaleAffineReductionIsIsoHomologyComparisonOfNatIso
    {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
    {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (e : F ≅ G) (K : CochainComplex A ℤ) (q : ℤ)
    (hF : IsIso (homologyComparison F K q)) :
    IsIso (homologyComparison G K q) := by
  have hexF := (isIso_homologyComparison_iff F K q).mp hF
  let S₀ : ShortComplex A :=
    ShortComplex.mk (K.toCycles (q - 1) q) (K.homologyπ q) (K.toCycles_comp_homologyπ (q - 1) q)
  have hFS : cyclesHomologyShortComplex F K q = S₀.map F := rfl
  have hGS : cyclesHomologyShortComplex G K q = S₀.map G := rfl
  let iso : cyclesHomologyShortComplex F K q ≅ cyclesHomologyShortComplex G K q :=
    hFS.symm ▸ hGS.symm ▸ S₀.mapNatIso e
  refine (isIso_homologyComparison_iff G K q).mpr ⟨?_, ?_⟩
  · exact (ShortComplex.exact_iff_of_iso iso).mp hexF.1
  · haveI : Epi (cyclesHomologyShortComplex F K q).g := hexF.2
    exact epi_g_of_iso iso

/-- **The derived counit is invertible at a complex with cohomology in `P`** for an exact left
adjoint adjunction, granted that the right adjoint's homology comparison is invertible on
K-injective resolutions with cohomology in `P` and the underived counit is invertible on `P`. -/
theorem etaleAffineReductionDerivedCounitIsIsoOfHomologyComparison
    {S : Type*} [Category* S] [Abelian S] [HasDerivedCategory S]
    {T : Type*} [Category* T] [Abelian T] [HasDerivedCategory T]
    {L : T ⥤ S} {R : S ⥤ T} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] [PreservesFiniteLimits R]
    (adj : L ⊣ R)
    (RF : DerivedCategory S ⥤ DerivedCategory T)
    (β : R.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor β (HomotopyCategory.quasiIso S (ComplexShape.up ℤ))]
    (hB : ∀ K : CochainComplex S ℤ, ∃ (I : CochainComplex S ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (P : ObjectProperty S) [P.IsClosedUnderIsomorphisms]
    (hcounit : ∀ M : S, P M → IsIso (adj.counit.app M))
    (hcomp : ∀ (I : CochainComplex S ℤ), I.IsKInjective → (∀ i, P (I.homology i)) →
      ∀ i, IsIso (homologyComparison R I i))
    (K : DerivedCategory S) (hK : ∀ i, P ((DerivedCategory.homologyFunctor S i).obj K)) :
    IsIso ((Stacks.DerivedFunctor.derivedAdjunction adj RF β hB).counit.app K) := by
  let q := HomotopyCategory.quotient S (ComplexShape.up ℤ)
  let Qh := DerivedCategory.Qh (C := S)
  obtain ⟨I, f, hfI, hf⟩ := hB (DerivedCategory.Q.objPreimage K)
  haveI : I.IsKInjective := hfI
  haveI : QuasiIso f := hf
  let eQ : Qh.obj (q.obj I) ≅ K :=
    (DerivedCategory.quotientCompQhIso S).app I ≪≫
      (asIso (DerivedCategory.Q.map f)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso K
  let eQ' : DerivedCategory.Q.obj I ≅ K :=
    (asIso (DerivedCategory.Q.map f)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso K
  have hIqc : ∀ i, P (I.homology i) := by
    intro i
    let eH : (DerivedCategory.homologyFunctor S i).obj K ≅ I.homology i :=
      (DerivedCategory.homologyFunctor S i).mapIso eQ'.symm ≪≫
        (DerivedCategory.homologyFunctorFactors S i).app I
    exact P.prop_of_iso eH (hK i)
  have hβI : IsIso (β.app (q.obj I)) :=
    (Stacks.CategoryTheory.Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      (R.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hB).2 Qh RF β I hfI
  have hcompI : ∀ i, IsIso (homologyComparison R I i) := hcomp I hfI hIqc
  have hcuI : ∀ i, IsIso (adj.counit.app (I.homology i)) := fun i => hcounit _ (hIqc i)
  have hQuasi : QuasiIso ((NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ)).app I) :=
    Stacks.CategoryTheory.Adjunction.quasiIso_mapHomologicalComplex_counit_app_adjunctionCounitHomology
      adj I hcompI hcuI
  have hHomCounit : IsIso (DerivedCategory.Qh.map
      (((Stacks.CategoryTheory.Adjunction.mapHomotopyCategoryAdjunction adj
        (ComplexShape.up ℤ)).counit).app (q.obj I))) := by
    change IsIso (DerivedCategory.Qh.map
      (q.map ((NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ)).app I)))
    exact (TauCeti.isIso_Qh_map_quotient_map_iff_quasiIso _).2 hQuasi
  have hfac := Stacks.DerivedFunctor.derivedAdjunction_counit_app adj RF β hB (q.obj I)
  have hcounitQ : IsIso ((Stacks.DerivedFunctor.derivedAdjunction adj RF β hB).counit.app
      (Qh.obj (q.obj I))) := by
    haveI : IsIso (β.app (q.obj I)) := hβI
    haveI : IsIso (L.mapDerivedCategory.map (β.app (q.obj I))) := Functor.map_isIso _ _
    haveI : IsIso (L.mapDerivedCategoryFactorsh.hom.app
        ((R.mapHomotopyCategory (ComplexShape.up ℤ)).obj (q.obj I))) :=
      NatIso.hom_app_isIso _ _
    haveI := hHomCounit
    have hcompIso : IsIso (L.mapDerivedCategory.map (β.app (q.obj I)) ≫
        (Stacks.DerivedFunctor.derivedAdjunction adj RF β hB).counit.app (Qh.obj (q.obj I))) := by
      rw [hfac]
      infer_instance
    haveI : IsIso (L.mapDerivedCategory.map (β.app (q.obj I)) ≫
        (Stacks.DerivedFunctor.derivedAdjunction adj RF β hB).counit.app (Qh.obj (q.obj I))) :=
      hcompIso
    exact IsIso.of_isIso_comp_left (L.mapDerivedCategory.map (β.app (q.obj I))) _
  exact (NatTrans.isIso_app_iff_of_iso _ eQ).mp hcounitQ

/-- The homology comparison of evaluation at the terminal étale chart of an affine scheme,
followed by restriction of scalars, is invertible on a K-injective complex with
quasi-coherent cohomology. -/
theorem etaleAffineReductionHomologyComparisonEvalRestrictScalars
    {R : CommRingCat.{u}} (U : Scheme.{u}) (hU : IsAffine U)
    (ψ : R ≃+* ((structureSheaf (schemeStack U).toSchPseudofunctor).obj.obj
      (op (schemeEtaleObj U (𝟙 U)))))
    (I : CochainComplex (SheafOfModules.{u + 1}
      (structureSheaf (schemeStack U).toSchPseudofunctor)) ℤ)
    (hI : I.IsKInjective)
    (hIqc : ∀ m : ℤ, (I.homology m).IsQuasicoherent) (i : ℤ) :
    IsIso (homologyComparison
      (SheafOfModules.evaluation (structureSheaf (schemeStack U).toSchPseudofunctor)
          (op (schemeEtaleObj U (𝟙 U))) ⋙
        ModuleCat.restrictScalars ψ.toRingHom) I i) := by
  let Y := (schemeStack U).toSchPseudofunctor
  let O := structureSheaf Y
  let V₀ := schemeEtaleObj U (𝟙 U)
  haveI : I.IsKInjective := hI
  have hV₀ : IsAffineEtaleObject V₀ := by
    apply (isAffineEtaleObject_iff V₀).2
    exact ⟨U, hU, ⟨Iso.refl _⟩⟩
  have hVan : ∀ (V : AlgebraicSpaceEtaleObject Y), IsAffineEtaleObject V →
      ∀ (p : ℕ), 0 < p → ∀ (m : ℤ),
      IsZero (((SheafOfModules.evaluation O (op V)).rightDerived p).obj (I.homology m)) := by
    intro V hV p hp m
    obtain ⟨A, hA, ⟨eSpace⟩⟩ := (isAffineEtaleObject_iff (X := Y) V).mp hV
    have hOver : ((I.homology m).over V).IsQuasicoherent :=
      sliceRestriction_isQuasicoherent _ (hIqc m) V
    have hSlice := affineEtaleH1Vanish Y V (I.homology m) A hA eSpace hOver p hp
    haveI : ∀ (X Y₁ : Sheaf ((etaleTopology Y).over V) AddCommGrpCat.{u + 1}) (a b : ℤ),
        Localization.HasSmallLocalizedHom.{u + 1}
          (HomologicalComplex.quasiIso (Sheaf ((etaleTopology Y).over V) AddCommGrpCat.{u + 1})
            (ComplexShape.up ℤ))
          ((CochainComplex.singleFunctor (Sheaf ((etaleTopology Y).over V) AddCommGrpCat.{u + 1}) 0).obj X⟦a⟧)
          ((CochainComplex.singleFunctor (Sheaf ((etaleTopology Y).over V) AddCommGrpCat.{u + 1}) 0).obj Y₁⟦b⟧) :=
      fun X Y₁ a b => inferInstance
    haveI : ∀ (X Y₁ : Sheaf ((etaleTopology Y).over V) AddCommGrpCat.{u + 1}) (a b : ℤ),
        Localization.HasSmallLocalizedHom.{u + 2}
          (HomologicalComplex.quasiIso (Sheaf ((etaleTopology Y).over V) AddCommGrpCat.{u + 1})
            (ComplexShape.up ℤ))
          ((CochainComplex.singleFunctor (Sheaf ((etaleTopology Y).over V) AddCommGrpCat.{u + 1}) 0).obj X⟦a⟧)
          ((CochainComplex.singleFunctor (Sheaf ((etaleTopology Y).over V) AddCommGrpCat.{u + 1}) 0).obj Y₁⟦b⟧) :=
      fun X Y₁ a b => ⟨small_self _⟩
    have hSub : Subsingleton
        (Sheaf.H.{u + 1} (((SheafOfModules.toSheaf O).obj (I.homology m)).over V) p) :=
      (Abelian.Ext.chgUniv).subsingleton_congr.mp hSlice
    exact Stacks.Cohomology.isZero_moduleCohomology_of_subsingleton_sheafH_over O V p
      (I.homology m) hSub
  have hExactEpiEval : (cyclesHomologyShortComplex
        (SheafOfModules.evaluation O (op V₀)) I i).Exact ∧
      Epi (cyclesHomologyShortComplex (SheafOfModules.evaluation O (op V₀)) I i).g := by
    have hSec := exact_and_epi_sections_of_acyclic_cover O I hI
      (fun V : AlgebraicSpaceEtaleObject Y => IsAffineEtaleObject V)
      etale_hasEnoughObjects hVan hV₀ i
    let Φ₁ : SheafOfModules.{u + 1} O ⥤ AddCommGrpCat.{u + 1} :=
      SheafOfModules.evaluation O (op V₀) ⋙ forget₂ (ModuleCat _) AddCommGrpCat.{u + 1}
    let Φ₂ : SheafOfModules.{u + 1} O ⥤ AddCommGrpCat.{u + 1} :=
      underlyingPresheaf O ⋙ (evaluation (AlgebraicSpaceEtaleObject Y)ᵒᵖ
        AddCommGrpCat.{u + 1}).obj (op V₀)
    let eΦ : Φ₁ ≅ Φ₂ :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun {M N} g => by ext x; rfl)
    let S₀ : ShortComplex (SheafOfModules.{u + 1} O) :=
      ShortComplex.mk (I.toCycles (i - 1) i) (I.homologyπ i) (I.toCycles_comp_homologyπ (i - 1) i)
    have hS₁ : (cyclesHomologyShortComplex (SheafOfModules.evaluation O (op V₀)) I i).map
        (forget₂ (ModuleCat _) AddCommGrpCat.{u + 1}) = S₀.map Φ₁ := rfl
    have hS₂ : (cyclesHomologyShortComplex (underlyingPresheaf O) I i).map
        ((evaluation (AlgebraicSpaceEtaleObject Y)ᵒᵖ AddCommGrpCat.{u + 1}).obj (op V₀)) =
        S₀.map Φ₂ := rfl
    rw [hS₂] at hSec
    let eS : S₀.map Φ₁ ≅ S₀.map Φ₂ := S₀.mapNatIso eΦ
    have hex1 : (S₀.map Φ₁).Exact := (ShortComplex.exact_iff_of_iso eS).mpr hSec.1
    have hepi1 : Epi (S₀.map Φ₁).g := by
      haveI : Epi (S₀.map Φ₂).g := hSec.2
      exact epi_g_of_iso eS.symm
    refine ⟨?_, ?_⟩
    · rw [ShortComplex.exact_iff_exact_map_forget₂, hS₁]
      exact hex1
    · have hepiForget : Epi ((forget₂ (ModuleCat _) AddCommGrpCat.{u + 1}).map
          (cyclesHomologyShortComplex (SheafOfModules.evaluation O (op V₀)) I i).g) := by
        have h2 : Epi ((cyclesHomologyShortComplex (SheafOfModules.evaluation O (op V₀)) I i).map
            (forget₂ (ModuleCat _) AddCommGrpCat.{u + 1})).g := by
          rw [hS₁]
          exact hepi1
        exact h2
      have hsurj : Function.Surjective
          ((forget₂ (ModuleCat _) AddCommGrpCat.{u + 1}).map
            (cyclesHomologyShortComplex (SheafOfModules.evaluation O (op V₀)) I i).g) :=
        (AddCommGrpCat.epi_iff_surjective _).mp hepiForget
      exact ConcreteCategory.epi_of_surjective _ hsurj
  refine isIso_homologyComparison_of_exact_of_epi _ I i ?_ ?_
  · have hmap : cyclesHomologyShortComplex
        (SheafOfModules.evaluation O (op V₀) ⋙ ModuleCat.restrictScalars ψ.toRingHom) I i =
        (cyclesHomologyShortComplex (SheafOfModules.evaluation O (op V₀)) I i).map
          (ModuleCat.restrictScalars ψ.toRingHom) := rfl
    rw [hmap]
    exact hExactEpiEval.1.map _
  · have hmap : cyclesHomologyShortComplex
        (SheafOfModules.evaluation O (op V₀) ⋙ ModuleCat.restrictScalars ψ.toRingHom) I i =
        (cyclesHomologyShortComplex (SheafOfModules.evaluation O (op V₀)) I i).map
          (ModuleCat.restrictScalars ψ.toRingHom) := rfl
    rw [hmap]
    haveI : Epi (cyclesHomologyShortComplex (SheafOfModules.evaluation O (op V₀)) I i).g :=
      hExactEpiEval.2
    change Epi ((ModuleCat.restrictScalars ψ.toRingHom).map
      (cyclesHomologyShortComplex (SheafOfModules.evaluation O (op V₀)) I i).g)
    exact Functor.map_epi _ _

end HodgeAtoms
