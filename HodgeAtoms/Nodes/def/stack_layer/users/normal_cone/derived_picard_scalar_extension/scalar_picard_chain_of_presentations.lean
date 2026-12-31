module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_chain_condition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.chain_isomorphic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_chain
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.module_truncation_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.reindex_coherences.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice

public section

set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [HasDerivedCategory (SheafOfModules.{w} O)]

/-- The chain condition holds for morphisms compared with the pushforwards. -/
private theorem scalarPicardChainCondition_of_isScalarChain {X D : Type*} [Category* X]
    [Category* D] (T : X ⥤ Arrow (SheafOfModules.{w} O)) (Q : X ⥤ D)
    (H : X → PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
    (h : ∀ K, (H K).Transition)
    (η : ∀ K, (((H K).reindex
        (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor (h K))
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))))
    (σ : ScalarComparisonFamily X D T Q H h η)
    (hσ : ∀ K, ScalarPresentationLaws (T.obj K) (H K) (h K) (η K) (σ K))
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (g : ∀ {K L : X} (_ : K ⟶ L),
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K))).Hom
        (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj L)))
        (quotientPicardRestriction J _) (quotientPicardRestriction J _))
    (hg : ∀ {K L : X} (f : K ⟶ L), IsAdditiveQuotientPushforward J
      ((SheafOfModules.toSheaf O).mapArrow.map (T.map f)) (g f))
    (mod : ∀ {K L : X} (f : K ⟶ L), Pseudofunctor.StrongTrans.Modification
      (((chain f).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).comp
        (η L)).toStrongTrans ((η K).comp (g f)).toStrongTrans)
    (hc : ∀ {K L : X} (f : K ⟶ L), IsScalarChain (hg f) (hσ K) (hσ L) (chain f) (mod f)) :
    ScalarPicardChainCondition X D T Q H h η σ chain := by
  refine ⟨fun {K L} f => ⟨g f, mod f, hg f, (hc f).isIso, (hc f).monoidal, fun U s =>
    ⟨(hg f).app_eq U, fun x W p => ?_⟩⟩⟩
  have e : ∀ (y : (H K).diagram.obj
      ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U)⟩)
      (q : (((η K).toStrongTrans.app ⟨op U⟩).toFunctor.obj y).torsor.sheaf.obj.obj (op W)),
      presentationSectionMap (hg f) (mod f) (hc f).isIso y q = _ := fun y q =>
    congrArg (sliceQuotientSectionMap
      ((presentationSquareIso (mod f) (hc f).isIso (op U)).inv.app y) W)
      (pushforwardSectionOf_eq _ _ _ ((hg f).app_eq U) _ W q)
  exact (congrArg (sliceQuotientSectionMap (((η L).toStrongTrans.app ⟨op U⟩).toFunctor.map _) W)
    (e _ _).symm).trans (((hc f).gen (op U) s x p).trans
      (congrArg ((presentationGenerators (T.obj L) (H L) (h L) (η L) (σ L) (hσ L)).gen (op U) s _)
        (e x p)))

/-- The chain representatives of a family of coherent scalar presentations:
they satisfy the generator comparison with the additive quotient pushforwards,
and they preserve identity, composition and equivalences. -/
@[blueprint "scalar_picard_chain_of_presentations"]
theorem scalarPicard_chainOfPresentations :
    letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
    let T : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
        Arrow (SheafOfModules.{w} O) :=
      goodTruncationArrow (SheafOfModules.{w} O)
    let Q : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
        DerivedCategory (SheafOfModules.{w} O) :=
      DerivedCategory.Q (C := SheafOfModules.{w} O)
    ∀ (H : CochainComplex (SheafOfModules.{w} O) ℤ →
        PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
      (h : ∀ K, (H K).Transition)
      (η : ∀ K, (((H K).reindex
          (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
        (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))
        (PicardStackDiagram.reindexTransition
          (multiplicativeScalarRestrictionSection O.obj).toFunctor (h K))
        (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))))
      (_ : ∀ K, CoherentScalarPicardPresentation (T.obj K) (H K) (h K) (η K)),
      ∃ (σ : ScalarComparisonFamily (CochainComplex (SheafOfModules.{w} O) ℤ) (DerivedCategory (SheafOfModules.{w} O)) T Q H h η)
        (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)),
        ScalarPicardGeneratorLaws (CochainComplex (SheafOfModules.{w} O) ℤ) (DerivedCategory (SheafOfModules.{w} O)) T Q H h η σ ∧
        ScalarPicardChainCondition (CochainComplex (SheafOfModules.{w} O) ℤ) (DerivedCategory (SheafOfModules.{w} O)) T Q H h η σ chain ∧
        (∀ K, (chain (𝟙 K)).IsIsomorphic PicardStackMorphism.id) ∧
        (∀ {K L M} (f : K ⟶ L) (g : L ⟶ M),
          (chain (f ≫ g)).IsIsomorphic ((chain f).comp (chain g))) ∧
        (∀ {K L} (f : K ⟶ L), IsIso (Q.map f) → PicardStackDiagram.IsEquivalence (chain f)) := by
  intro T Q H h η hP
  choose σ hσ using fun K => (hP K).compatible
  have hσ' : ∀ K, ScalarPresentationLaws (T.obj K) (H K) (h K) (η K) (σ K) := hσ
  have hη : ∀ K, PicardStackDiagram.IsEquivalence (η K) := fun K =>
    (hP K).presentation.isEquivalence
  have hg : ∀ {K L} (f : K ⟶ L), IsAdditiveQuotientPushforward J
      ((SheafOfModules.toSheaf O).mapArrow.map (T.map f)) _ := fun f =>
    additiveQuotientPushforward_spec J ((SheafOfModules.toSheaf O).mapArrow.map (T.map f))
  choose chain mod hc using fun K L (f : K ⟶ L) => exists_scalarChain_of_pushforward (hg f) (hη L)
    (hP K).presentation.monoidalCoherences (hP L).presentation.monoidalCoherences (hσ' K) (hσ' L)
  refine ⟨σ, fun {K L} f => chain K L f, ⟨hσ⟩,
    scalarPicardChainCondition_of_isScalarChain J O T Q H h η σ hσ' (fun {K L} f => chain K L f)
      _ hg (fun {K L} f => mod K L f) (fun {K L} f => hc K L f), fun K => ?_, fun {K L M} f g => ?_,
    fun {K L} f hf => ?_⟩
  · exact (hc K K (𝟙 K)).isIsomorphic_id (T.map_id K) (hη K)
  · exact IsScalarChain.isIsomorphic_comp (T.map_comp f g) (hη M) (hc K L f) (hc L M g)
      (hc K M (f ≫ g))
  · exact (hc K L f).isEquivalence (hη K) (hη L)
      (moduleTruncationPushforward_isEquivalence O f hf _ (hg f))

end HodgeAtoms.Stack