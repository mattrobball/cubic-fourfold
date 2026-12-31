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
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point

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


/-- Every section at a big site object is the universal section at
a total space object after transport by a base isomorphism. -/
theorem regularSpecialization_sectionLift {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {r : ℕ} {M : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r M)
    (x : X.toSchPseudofunctor.CoGrothendieck) (m : M.carrier.val.obj (op x)) :
    ∃ (y : V.total.toSchPseudofunctor.CoGrothendieck)
      (σ : (Pseudofunctor.CoGrothendieck.map V.proj).obj y ≅ x),
      M.carrier.val.map σ.hom.op m = V.universal.1 (op y) := by
  let P := M.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let L := sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map V.proj).op P V.universal
  let : L.IsEquivalence := V.represents
  let y := L.objPreimage (P.elementsMk (op x) m)
  have e : P.elementsMk (op x) m ≅ L.obj y := (L.objObjPreimageIso _).symm
  dsimp only [L] at e
  rw [sectionElementsPrecomp_obj] at e
  exact ⟨y.unop, ((Functor.Elements.π P).mapIso e).unop, e.hom.2⟩

/-- For a single presented obstruction arrow and arbitrary section, the
covering condition on the cone equation sieve is independent of the
covering family of conormal frames. -/
theorem regularSpecialization_frameIndependent {k : Type} [Field k]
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
    (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
        (frame : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation d ψ M₁ dualIso₁ c w s)
        (cover : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
    (Other : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
        (frame₂ : ∀ c n w s, Other c n w s → IsConormalFrame hX.1 hB.1 E.presentation d ψ M₁ dualIso₁ c w s)
        (cover₂ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Other c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
    (x : X.X.toSchPseudofunctor.CoGrothendieck) (m : M₁.carrier.val.obj (op x)) :
    conePointSieve δ Good x m ∈ Scheme.fppfTopology x.base ↔
      conePointSieve δ Other x m ∈ Scheme.fppfTopology x.base := by
  obtain ⟨Q, hQ⟩ := behrendFantechiQuotientPart_exists_over X hX.1 M₀ M₁ δ V₁
  obtain ⟨_, _, _, crit⟩ := exists_realizedCone_pointCriterion hX hB p E h M₁ M₀ δ d hY₁ hY₀
    ι ψ hψ dualIso₀ dualIso₁ dualIsoEq V₁ Q hQ
  obtain ⟨y, σ, hs⟩ := regularSpecialization_sectionLift V₁ x m
  have : IsIso σ.hom.base := inferInstanceAs
    (IsIso ((Pseudofunctor.CoGrothendieck.forget _).map σ.hom))
  have htest := (crit Good frame cover y).symm.trans (crit Other frame₂ cover₂ y)
  rw [← hs,
    conePointSieve_pullback (N₀ := M₀) (N := M₁) (δ := δ) (Good := Good) σ.hom m,
    conePointSieve_pullback (N₀ := M₀) (N := M₁) (δ := δ) (Good := Other) σ.hom m] at htest
  exact (Scheme.fppfTopology.pullback_mem_iff_of_isIso (i := σ.hom.base)).symm.trans
    (htest.trans (Scheme.fppfTopology.pullback_mem_iff_of_isIso (i := σ.hom.base)))

end HodgeAtoms.Stack
