module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_slice_fibre_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_pure_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.extension_chain
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.reindex_coherences.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_chain_object

/-!
# Slice equivalences of coherent scalar extensions

Two coherent scalar Picard extensions, one over the site and one over a slice, whose arrows of
modules agree over the slice, are related by equivalences natural in the localized maps.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {U : C}
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

/-- Coherent scalar extensions over a site and over a slice, with a linear comparison of their
arrows of modules over the slice, have equivalent diagrams over the slice, naturally in localized
maps, with the expected fibres and restrictions to scalar one. -/
@[blueprint "coherent_scalar_slice_equivalence"]
theorem exists_coherentScalarSliceEquivalence {X XU D DU : Type*} [Category* X] [Category* XU]
    [Category* D] [Category* DU] {T : X ⥤ Arrow (SheafOfModules.{w} O)}
    {TU : XU ⥤ Arrow (SheafOfModules.{w} (O.over U))} {Q : X ⥤ D} {QU : XU ⥤ DU} (R : X ⥤ XU)
    {E : ScalarPicardExtensionData T Q} {EU : ScalarPicardExtensionData TU QU}
    (hE : CoherentScalarPicardExtension E) (hEU : CoherentScalarPicardExtension EU)
    (truncation : (T ⋙ (SheafOfModules.toSheaf O).mapArrow) ⋙
        (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
      R ⋙ (TU ⋙ (SheafOfModules.toSheaf (O.over U)).mapArrow))
    (hlin₀ : ∀ (K : X) (V : (Over U)ᵒᵖ) (s : (O.over U).obj.obj V)
      (m : ((SheafOfModules.overFunctor O U).obj (T.obj K).left).val.obj V),
      (truncation.hom.app K).left.hom.app V (s • m) =
        s • (show (TU.obj (R.obj K)).left.val.obj V from (truncation.hom.app K).left.hom.app V m))
    (hlin₁ : ∀ (K : X) (V : (Over U)ᵒᵖ) (s : (O.over U).obj.obj V)
      (m : ((SheafOfModules.overFunctor O U).obj (T.obj K).right).val.obj V),
      (truncation.hom.app K).right.hom.app V (s • m) =
        s • (show (TU.obj (R.obj K)).right.val.obj V from
          (truncation.hom.app K).right.hom.app V m)) :
    ∃ η : ∀ K, ((E.diagram K).reindex
        (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).Hom (EU.diagram (R.obj K))
        (PicardStackDiagram.reindexTransition
          (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op) (E.transition K))
        (EU.transition (R.obj K)),
      (∀ K, PicardStackDiagram.IsEquivalence (η K)) ∧
      (∀ {K L} (f : K ⟶ L),
        (((@E.map K L (Q.map f)).reindex
            (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).comp (η L)).IsIsomorphic
          ((η K).comp (@EU.map (R.obj K) (R.obj L) (QU.map (R.map f))))) ∧
      ScalarPicardExtensionData.IsSliceFibrePresentation J O U R E EU truncation η ∧
      ∀ K, ∃ gt : (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
              ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))).Hom
          (PicardStackDiagram.ofArrow (J.over U)
            ((SheafOfModules.toSheaf (O.over U)).mapArrow.obj (TU.obj (R.obj K))))
          (quotientPicardRestriction (J.over U) _) (quotientPicardRestriction (J.over U) _),
        IsAdditiveQuotientPushforward (J.over U) (truncation.hom.app K) gt ∧
        PicardStackMorphism.IsIsomorphic
          (((η K).reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).comp
            (EU.comparison (R.obj K)))
          (((slicePureComparison O U (E.diagram K) (E.transition K)).comp
            (((E.comparison K).reindex (Over.forget U).op).comp
              (quotientPicardSliceRestriction J U
                ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K))))).comp gt) := by
  obtain ⟨σ, hσ, hch⟩ := hE.exists_scalarChains
  obtain ⟨σU, hσU, hchU⟩ := hEU.exists_scalarChains
  have hη : ∀ K, PicardStackDiagram.IsEquivalence (E.comparison K) := fun K =>
    (E.scalar K).isEquivalence
  have hηU : ∀ K, PicardStackDiagram.IsEquivalence (EU.comparison K) := fun K =>
    (EU.scalar K).isEquivalence
  have A : ∀ K, SliceChainData (hσ K) (hσU (R.obj K)) (truncation.hom.app K) := fun K =>
    Classical.choice (nonempty_sliceChainData (hσ K) (hσU (R.obj K)) (truncation.hom.app K)
      (hlin₀ K) (hlin₁ K) (E.scalar K).monoidalCoherences (hηU (R.obj K))
      (EU.scalar (R.obj K)).monoidalCoherences)
  refine ⟨fun K => (A K).chain, fun K => ?_, fun {K L} f => ?_, ⟨fun K V => ?_⟩, fun K => ?_⟩
  · exact (A K).isEquivalence (hη K) (hηU (R.obj K)) (truncation.app K) rfl
  · obtain ⟨g, hg, modf, hf⟩ := hch f
    obtain ⟨gU, hgU, modU, hfU⟩ := hchU (R.map f)
    have h₁ := SliceChainData.square (A K) (A L) (truncation.hom.naturality f) hf hfU
      (hηU (R.obj L))
    exact (((E.roofs.1 f).reindex _).comp (PicardStackMorphism.IsIsomorphic.refl (A L).chain)).trans
      (h₁.trans ((PicardStackMorphism.IsIsomorphic.refl (A K).chain).comp
        (EU.roofs.1 (R.map f)).symm))
  · exact (A K).nonempty_fibre_iso V
  · exact (A K).exists_pushforward

end HodgeAtoms.Stack
