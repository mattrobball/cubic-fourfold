module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_h1_vanish
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations
import StacksFrontier.Algebra.Homology.AdjunctionCounitHomology
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.DerivedAdjunction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.HomologyComparisonCriteria
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.SectionwiseHomology
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ModuleCohomologyOverObjectVanishing
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EvaluationConservative
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_qcoherent_locality
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

public noncomputable section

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

/-- Evaluation of a K-injective complex with quasi-coherent cohomology
commutes with homology at every affine étale object. -/
theorem affineEtaleEvaluation_homologyComparison
    (X : StackInGroupoids.{u}) (V₀ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hV₀ : IsAffineEtaleObject V₀)
    (I : CochainComplex (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) ℤ)
    (hI : I.IsKInjective)
    (hIqc : ∀ m : ℤ, (I.homology m).IsQuasicoherent) (i : ℤ) :
    IsIso (homologyComparison
      (SheafOfModules.evaluation (structureSheaf X.toSchPseudofunctor) (op V₀)) I i) := by
  let Y := X.toSchPseudofunctor
  let O := structureSheaf Y
  haveI : I.IsKInjective := hI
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
  exact (isIso_homologyComparison_iff _ I i).mpr hExactEpiEval

end HodgeAtoms
