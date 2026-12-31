module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_extension_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_chain_of_presentations
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_extension_of_chain
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_coherent_of_chain

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section ScalarExtensionOfDiagrams

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [HasDerivedCategory (SheafOfModules.{w} O)]

/-- Given coherent scalar presentations of the good truncations of module complexes,
scalar Picard extension data exist with those diagrams, compatible with the
additive quotient pushforwards and satisfying the localization laws. -/
@[blueprint "scalar_picard_extension_of_diagrams"]
theorem scalarPicard_extensionOfDiagrams :
    letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
    let T := goodTruncationArrow (SheafOfModules.{w} O)
    let Q := DerivedCategory.Q (C := SheafOfModules.{w} O)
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
      ∃ E : ScalarPicardExtensionData T Q,
        E.diagram = H ∧ HEq E.transition h ∧ HEq E.comparison η ∧
          CoherentScalarPicardExtension E := by
  intro T Q H h η hcoh
  obtain ⟨σ, chain, hσ, hchain, hid, hcomp, hequiv⟩ :=
    scalarPicard_chainOfPresentations J O H h η hcoh
  obtain ⟨E, hdiag, htrans, hcompE, hchainE⟩ :=
    scalarPicard_extensionOfChain J O H h η hcoh σ chain hchain hid hcomp hequiv
  subst H
  have ht : E.transition = h := eq_of_heq htrans
  subst h
  have hc : E.comparison = η := eq_of_heq hcompE
  subst η
  have hch : @E.chain = @chain := by
    funext K L f
    exact eq_of_heq (hchainE f)
  subst chain
  exact ⟨E, rfl, HEq.rfl, HEq.rfl,
    scalarPicard_coherentOfChain J O E σ hσ hchain⟩

end ScalarExtensionOfDiagrams

end HodgeAtoms.Stack
