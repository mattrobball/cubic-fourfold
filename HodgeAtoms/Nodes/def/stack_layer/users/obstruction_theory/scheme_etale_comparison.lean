module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_etale_category_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_dense_subsite_public.schemeEtaleComparison_denseSubsite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.Equivalence
import TauCeti.Algebra.Homology.Ext.Map.Adjunction
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# Comparison of the small étale site of a scheme with the étale site of its stack

New-layer restatement (over all schemes of a universe `u`, no base) of the old file
`…etale_site_cohomology/scheme_etale_comparison.lean` and its nodes
`representable_morphism_etale_iff` and `abelian_sheaf_cohomology_equivalence` (stated there for
`ℂ`-schemes at universe 0; nothing in them uses the complex numbers).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasExt.standard


/-- The comparison induces an equivalence of the categories of abelian sheaves (at the universe
`u` of the small étale site) and identifies Ext-from-constant-`ℤ` cohomology, naturally and
compatibly with connecting maps. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_etale_comparison.abelian_sheaf_cohomology_equivalence"]
theorem schemeEtaleComparison_abelianSheafCohomologyEquivalence (S : Scheme.{u}) :
    ∃ (hJ : HasSheafify S.smallEtaleTopology AddCommGrpCat.{u})
      (hK : HasSheafify (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u}),
      letI : HasSheafify S.smallEtaleTopology AddCommGrpCat.{u} := hJ
      letI : HasSheafify (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u} := hK
      letI : (schemeEtaleComparisonFunctor S).IsDenseSubsite S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor) := schemeEtaleComparison_denseSubsite S
      ∃ (hPush : ((schemeEtaleComparisonFunctor S).sheafPushforwardContinuous AddCommGrpCat.{u} S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor)).IsEquivalence),
      letI : ((schemeEtaleComparisonFunctor S).sheafPushforwardContinuous AddCommGrpCat.{u} S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor)).IsEquivalence := hPush
      let E : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u} ≌ Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
        ((schemeEtaleComparisonFunctor S).sheafPushforwardContinuous AddCommGrpCat.{u} S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor)).asEquivalence
      letI : E.functor.IsRightAdjoint := E.toAdjunction'.isRightAdjoint
      letI : E.functor.PreservesZeroMorphisms :=
        Functor.preservesZeroMorphisms_of_isRightAdjoint E.functor
      ∃ (θ : ∀ (F : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u}) (n : ℕ),
        Sheaf.H (E.functor.obj F) n ≃+ Sheaf.H F n),
        (∀ {F G' : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u}}
          (f : F ⟶ G') (n : ℕ) (x : Sheaf.H (E.functor.obj F) n),
          θ G' n (Sheaf.H.map (E.functor.map f) n x) =
            Sheaf.H.map f n (θ F n x)) ∧
        (∀ (T : ShortComplex (Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u})) (hT : T.ShortExact),
          ∃ (hS : (E.functor.mapShortComplex.obj T).ShortExact),
          ∀ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
            (x : Sheaf.H (E.functor.mapShortComplex.obj T).X₃ n₀),
            θ T.X₁ n₁ (Sheaf.H.δ hS n₀ n₁ h x) =
              Sheaf.H.δ hT n₀ n₁ h (θ T.X₃ n₀ x)) := by
  haveI : (schemeEtaleComparisonFunctor S).IsDenseSubsite S.smallEtaleTopology
      (schemeObjectSite (schemeStack S).toSchPseudofunctor) :=
    schemeEtaleComparison_denseSubsite S
  haveI : (schemeEtaleComparisonFunctor S).IsEquivalence :=
    schemeEtaleComparison_categoryEquivalence S
  have hJ : HasSheafify S.smallEtaleTopology AddCommGrpCat.{u} := inferInstance
  haveI : (schemeEtaleComparisonFunctor S).asEquivalence.symm.inverse.IsDenseSubsite
      S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor) :=
    schemeEtaleComparison_denseSubsite S
  have hPush : ((schemeEtaleComparisonFunctor S).sheafPushforwardContinuous
      AddCommGrpCat.{u} S.smallEtaleTopology
      (schemeObjectSite (schemeStack S).toSchPseudofunctor)).IsEquivalence :=
    CategoryTheory.Equivalence.isEquivalence_functor
      (CategoryTheory.Equivalence.sheafCongr
        (schemeObjectSite (schemeStack S).toSchPseudofunctor) S.smallEtaleTopology
        (schemeEtaleComparisonFunctor S).asEquivalence.symm AddCommGrpCat.{u})
  haveI := hJ
  haveI := hPush
  have hK : HasSheafify (schemeObjectSite (schemeStack S).toSchPseudofunctor)
      AddCommGrpCat.{u} :=
    Functor.IsDenseSubsite.hasSheafify_of_isEquivalence S.smallEtaleTopology
      (schemeObjectSite (schemeStack S).toSchPseudofunctor)
      (schemeEtaleComparisonFunctor S)
  refine ⟨hJ, hK, ?_⟩
  refine ⟨hPush, ?_⟩
  haveI := hK
  let Eext : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor)
      AddCommGrpCat.{u} ≌ Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
    ((schemeEtaleComparisonFunctor S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology
      (schemeObjectSite (schemeStack S).toSchPseudofunctor)).asEquivalence
  haveI : Eext.functor.IsRightAdjoint := Eext.toAdjunction'.isRightAdjoint
  haveI : Eext.functor.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isRightAdjoint Eext.functor
  haveI : ∀ X, Limits.HasLimitsOfShape
      (StructuredArrow X (schemeEtaleComparisonFunctor S).op) AddCommGrpCat.{u} :=
    fun X ↦
      have : Limits.HasInitial
          (StructuredArrow X (schemeEtaleComparisonFunctor S).op) :=
        (mkInitialOfLeftAdjoint (schemeEtaleComparisonFunctor S).op
          (schemeEtaleComparisonFunctor S).op.asEquivalence.symm.toAdjunction X).hasInitial
      ⟨fun _ ↦ inferInstance⟩
  let cIso : (constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ≅
      Eext.functor.obj ((constantSheaf
        (schemeObjectSite (schemeStack S).toSchPseudofunctor)
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) :=
    ((Functor.isoWhiskerLeft (Functor.const _)
      ((schemeEtaleComparisonFunctor S).pushforwardContinuousSheafificationCompatibility
        AddCommGrpCat.{u} S.smallEtaleTopology
        (schemeObjectSite (schemeStack S).toSchPseudofunctor)).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.constCompWhiskeringLeftIso _ (schemeEtaleComparisonFunctor S).op)
        (presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u})).app
          (AddCommGrpCat.of (ULift.{u} ℤ))).symm
  haveI : IsIso cIso.hom := inferInstance
  have hAddPush : ((schemeEtaleComparisonFunctor S).sheafPushforwardContinuous
      AddCommGrpCat.{u} S.smallEtaleTopology
      (schemeObjectSite (schemeStack S).toSchPseudofunctor)).Additive := inferInstance
  haveI : Eext.functor.Additive := hAddPush
  have hφ : ∀ (F : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor)
      AddCommGrpCat.{u}) (n : ℕ),
      Function.Bijective (Sheaf.H.pullback Eext.functor cIso.hom F n) := by
    intro F n
    have hmap : Function.Bijective
        (Eext.functor.mapExtAddHom
          ((constantSheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor)
            AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) F n) :=
      Adjunction.mapExt_bijective_of_isIso_unit_app Eext.toAdjunction _ F n
    have hpre : Function.Bijective
        ((CategoryTheory.Abelian.Ext.mk₀ cIso.hom).precomp (Eext.functor.obj F)
          (zero_add n)) := by
      have he := (TauCeti.extAddEquivOfIso (asIso cIso.hom).symm
        (Iso.refl (Eext.functor.obj F)) n).bijective
      convert he using 1
      funext x
      show (CategoryTheory.Abelian.Ext.mk₀ cIso.hom).comp x (zero_add n) = _
      simp [TauCeti.extAddEquivOfIso_apply]
    convert hpre.comp hmap using 1
    funext x
    show Sheaf.H.pullback Eext.functor cIso.hom F n x =
      (CategoryTheory.Abelian.Ext.mk₀ cIso.hom).comp
        (Eext.functor.mapExtAddHom _ F n x) (zero_add n)
    rw [Sheaf.H.pullback_apply, Functor.mapExtAddHom_apply]
  let θdef : ∀ (F : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor)
      AddCommGrpCat.{u}) (n : ℕ),
      Sheaf.H (Eext.functor.obj F) n ≃+ Sheaf.H F n :=
    fun F n ↦ (AddEquiv.ofBijective (Sheaf.H.pullback Eext.functor cIso.hom F n)
      (hφ F n)).symm
  have hθ : ∀ (F : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor)
      AddCommGrpCat.{u}) (n : ℕ) (x : Sheaf.H (Eext.functor.obj F) n),
      Sheaf.H.pullback Eext.functor cIso.hom F n (θdef F n x) = x := by
    intro F n x
    have h := AddEquiv.apply_symm_apply
      (AddEquiv.ofBijective (Sheaf.H.pullback Eext.functor cIso.hom F n) (hφ F n)) x
    exact h
  have hnat : ∀ {F G' : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor)
      AddCommGrpCat.{u}} (f : F ⟶ G') (n : ℕ)
      (x : Sheaf.H (Eext.functor.obj F) n),
      θdef G' n (Sheaf.H.map (Eext.functor.map f) n x) =
        Sheaf.H.map f n (θdef F n x) := by
    intro F G' f n x
    apply (hφ G' n).injective
    rw [hθ, Sheaf.H.pullback_naturality, hθ]
  have hδ : ∀ (T : ShortComplex
      (Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u}))
      (hT : T.ShortExact),
      ∃ (hS : (Eext.functor.mapShortComplex.obj T).ShortExact),
      ∀ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
        (x : Sheaf.H (Eext.functor.mapShortComplex.obj T).X₃ n₀),
        θdef T.X₁ n₁ (Sheaf.H.δ hS n₀ n₁ h x) =
          Sheaf.H.δ hT n₀ n₁ h (θdef T.X₃ n₀ x) := by
    intro T hT
    refine ⟨hT.map_of_exact Eext.functor, ?_⟩
    intro n₀ n₁ h x
    apply (hφ T.X₁ n₁).injective
    rw [hθ, Sheaf.H.pullback_δ, hθ]
  exact ⟨θdef, hnat, hδ⟩

/-- For a scheme `S`: the functor of points `h_S` is an algebraic space; a morphism of schemes
`U ⟶ S` is étale exactly when the induced morphism of algebraic spaces is; the comparison functor
from the small étale site of `S` to the scheme-object étale site of `h_S` is an equivalence that
preserves and reflects covering sieves and is a dense-subsite comparison; and it induces the
abelian-sheaf cohomology comparison. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_etale_comparison"]
theorem schemeEtaleComparison (S : Scheme.{u}) :
    IsAlgebraicSpace (yoneda.obj S) ∧
      (∀ (U : Scheme.{u}) (f : U ⟶ S), Etale f ↔ IsEtaleSpaceHom (AlgSpace.ofScheme.map f)) ∧
      (((schemeEtaleComparisonFunctor S).IsEquivalence ∧
        ∀ (U : S.Etale) (R : Sieve U),
          (R ∈ S.smallEtaleTopology U) ↔
            R.functorPushforward (schemeEtaleComparisonFunctor S) ∈
              schemeObjectSite (schemeStack S).toSchPseudofunctor
                ((schemeEtaleComparisonFunctor S).obj U)) ∧
        (Nonempty ((schemeEtaleComparisonFunctor S).IsDenseSubsite
          S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor)) ∧
         (∃ (hJ : HasSheafify S.smallEtaleTopology AddCommGrpCat.{u})
            (hK : HasSheafify (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u}),
            letI : HasSheafify S.smallEtaleTopology AddCommGrpCat.{u} := hJ
            letI : HasSheafify (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u} := hK
            letI : (schemeEtaleComparisonFunctor S).IsDenseSubsite S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor) := schemeEtaleComparison_denseSubsite S
            ∃ (hPush : ((schemeEtaleComparisonFunctor S).sheafPushforwardContinuous AddCommGrpCat.{u} S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor)).IsEquivalence),
            letI : ((schemeEtaleComparisonFunctor S).sheafPushforwardContinuous AddCommGrpCat.{u} S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor)).IsEquivalence := hPush
            let E : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u} ≌ Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
              ((schemeEtaleComparisonFunctor S).sheafPushforwardContinuous AddCommGrpCat.{u} S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor)).asEquivalence
            letI : E.functor.IsRightAdjoint := E.toAdjunction'.isRightAdjoint
            letI : E.functor.PreservesZeroMorphisms :=
              Functor.preservesZeroMorphisms_of_isRightAdjoint E.functor
            ∃ (θ : ∀ (F : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u}) (n : ℕ),
              Sheaf.H (E.functor.obj F) n ≃+ Sheaf.H F n),
              (∀ {F G' : Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u}}
                (f : F ⟶ G') (n : ℕ) (x : Sheaf.H (E.functor.obj F) n),
                θ G' n (Sheaf.H.map (E.functor.map f) n x) =
                  Sheaf.H.map f n (θ F n x)) ∧
              (∀ (T : ShortComplex (Sheaf (schemeObjectSite (schemeStack S).toSchPseudofunctor) AddCommGrpCat.{u})) (hT : T.ShortExact),
                ∃ (hS : (E.functor.mapShortComplex.obj T).ShortExact),
                ∀ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
                  (x : Sheaf.H (E.functor.mapShortComplex.obj T).X₃ n₀),
                  θ T.X₁ n₁ (Sheaf.H.δ hS n₀ n₁ h x) =
                    Sheaf.H.δ hT n₀ n₁ h (θ T.X₃ n₀ x))))) := by
  refine ⟨(AlgSpace.ofScheme.obj S).property, ?_⟩
  refine ⟨schemeYoneda_morphism_isEtale_iff S, ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨schemeEtaleComparison_categoryEquivalence S, ?_⟩
    intro U R
    exact (schemeEtaleComparison_denseSubsite S).functorPushforward_mem_iff.symm
  · exact ⟨⟨schemeEtaleComparison_denseSubsite S⟩,
      schemeEtaleComparison_abelianSheafCohomologyEquivalence S⟩

end HodgeAtoms.Stack
