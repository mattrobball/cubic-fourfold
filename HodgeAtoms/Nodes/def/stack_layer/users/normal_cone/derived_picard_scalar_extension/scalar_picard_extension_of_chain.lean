module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_chain_condition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_extension_of_chain_aux
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.localized_picard_assignment_of_classes
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_morphism_class_category
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [HasDerivedCategory (SheafOfModules.{w} O)]

/-- A family of coherent scalar presentations with chain representatives
 satisfying the comparison, identity, composition and equivalence laws gives
scalar Picard extension data with the given diagrams and comparisons. -/
@[blueprint "scalar_picard_extension_of_chain"]
theorem scalarPicard_extensionOfChain :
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
      (hcoh : ∀ K, CoherentScalarPicardPresentation (T.obj K) (H K) (h K) (η K))
      (σ : ScalarComparisonFamily (CochainComplex (SheafOfModules.{w} O) ℤ) (DerivedCategory (SheafOfModules.{w} O)) T Q H h η)
      (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
      (hchain : ScalarPicardChainCondition (CochainComplex (SheafOfModules.{w} O) ℤ) (DerivedCategory (SheafOfModules.{w} O)) T Q H h η σ chain)
      (hid : ∀ K, (chain (𝟙 K)).IsIsomorphic PicardStackMorphism.id)
      (hcomp : ∀ {K L M} (f : K ⟶ L) (g : L ⟶ M),
        (chain (f ≫ g)).IsIsomorphic ((chain f).comp (chain g)))
      (hequiv : ∀ {K L} (f : K ⟶ L), IsIso (Q.map f) → PicardStackDiagram.IsEquivalence (chain f)),
      ∃ E : ScalarPicardExtensionData (X := CochainComplex (SheafOfModules.{w} O) ℤ) (D := DerivedCategory (SheafOfModules.{w} O)) T Q,
        E.diagram = H ∧ HEq E.transition h ∧ HEq E.comparison η ∧
        ∀ {K L} (f : K ⟶ L), HEq (E.chain f) (chain f) := by
  letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
  intro T Q H h η hcoh σ chain hchain hid hcomp hequiv
  obtain ⟨map, hmap⟩ :=
    scalarPicard_localizedAssignment_of_chain H h Q
      (HomologicalComplex.quasiIso (SheafOfModules.{w} O) (ComplexShape.up ℤ))
      chain hid hcomp hequiv
      (fun {K L} f hf =>
        (DerivedCategory.isIso_Q_map_iff_quasiIso (SheafOfModules.{w} O) f).2 hf)
  obtain ⟨E, hd, ht, hc, -, hch⟩ :=
    scalarPicard_extensionData_of_parts J O T Q H h η hcoh chain
      (fun {K L} f => scalarPicard_chainQuotient_of_condition H h η σ chain hchain f)
      map hmap
  exact ⟨E, hd, ht, hc, hch⟩

end HodgeAtoms.Stack