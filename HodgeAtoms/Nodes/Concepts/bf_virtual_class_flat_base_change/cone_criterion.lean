module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.point_transport

import HodgeAtoms.Nodes.def.stack_layer.stack_over.slice_property.of_slice_equivalence

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks


/-- For a separated finite type Deligne–Mumford stack over a smooth pure-dimensional algebraic stack over a field, take a relative perfect obstruction theory satisfying the cone hypotheses, a two-term finite locally free presentation of its resolution with the induced obstruction arrow, and a termwise dual presentation respecting the differential. Given a total space of the dual negative term and its Behrend–Fantechi quotient part over the specified base, there is a presentation-compatible closed cone over the quotient projection realizing the obstruction arrow. For every family of conormal frames covering points fppf locally, a point of the total space lies in the inverse image of this cone exactly when the cone equation sieve of its universal section for that family is fppf covering. -/
theorem exists_realizedCone_pointCriterion {k : Type} [Field k]
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ} (h : E.ConeHypotheses hX hB p r₁ r₀)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    {Y₁ Y₀ : Mod(X.X.toSchPseudofunctor)} (d : Y₁ ⟶ Y₀)
    (hY₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) Y₁)
    (hY₀ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) Y₀)
    (ι : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ≅
      DerivedCategory.Q.obj E.resolution)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      E.presentation.cotangentObject hX.1 hB.1) (hψ : ι.hom ≫ E.morphism = ψ)
    (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ Y₀.dual)
    (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ Y₁.dual)
    (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
        dualIso₀.hom ≫ (MonoidalClosed.pre d).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))))
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁)
    (hQeq : Q.ambient.toBase = Q.ambientProj.vcomp X.toBase) :
    ∃ cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X, cone.p = Q.ambientProj ∧
      BfConeRealizesObstructionArrow.{0, 0} hX.1 hB.1 p E cone V₁ (Q.bundleEq ▸ Q.quotient).left ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation d ψ M₁ dualIso₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : V₁.total.toSchPseudofunctor.CoGrothendieck),
        (cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left).objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y) (V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base := by
  obtain ⟨g, hg⟩ := StackOver.ofSlice_sliceProperty_equiv X
  exact exists_realizedCone_pointCriterion_of_slice hX hB p E h M₁ M₀ δ d hY₁ hY₀ ι ψ hψ
    dualIso₀ dualIso₁ dualIsoEq V₁ Q hQeq g hg

end HodgeAtoms.Stack
