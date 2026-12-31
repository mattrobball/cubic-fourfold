module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normalized_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_bundle_squares

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Dual modules for the given resolution and a two-term presentation with
compatible dual differential for testing sections on conormal frames. -/
structure BigJFixedConeTest
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (r₁ r₀ : ℕ) (M₁ : StackFiniteLocallyFreeModule X.X) where
  M₀ : StackFiniteLocallyFreeModule X.X
  δ : M₀.carrier ⟶ M₁.carrier
  rank₁ : ∀ x, ∀ t : x.base, (M₁.pullback x).rank t = r₁
  rank₀ : ∀ x, ∀ t : x.base, (M₀.pullback x).rank t = r₀
  dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
      (stackFiniteLocallyFree_toEtale M₀) ≅ (E.resolution.X 0).dual
  dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
      (stackFiniteLocallyFree_toEtale M₁) ≅ (E.resolution.X (-1)).dual
  /-- The dual identifications are compatible with the obstruction arrow. -/
  dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
      dualIso₀.hom ≫ (MonoidalClosed.pre (E.resolution.d (-1) 0)).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.X.toSchPseudofunctor)))
  P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution)
  frameIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
      (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual
  frameIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
      (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual
  /-- The dual identifications are compatible with the obstruction arrow. -/
  frameIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap δ) ≫ frameIso₁.hom =
      frameIso₀.hom ≫ (MonoidalClosed.pre P.differential).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.X.toSchPseudofunctor)))

/-- The section satisfies the cone equations locally in conormal frames. -/
def BigJFixedConeTest.holds
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    {hX : IsSeparatedDMFiniteType X} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom X B} {E : RelativePerfectObstructionTheory p.left hX.1 hB.1}
    {r₁ r₀ : ℕ} {M₁ : StackFiniteLocallyFreeModule X.X}
    (T : BigJFixedConeTest hX hB p E r₁ r₀ M₁)
    (x : X.X.toSchPseudofunctor.CoGrothendieck) (m : M₁.carrier.val.obj (op x)) : Prop :=
  conePointSieve T.δ (fun c _ w s =>
    IsConormalFrame hX.1 hB.1 E.presentation T.P.differential
      (T.P.iso.hom ≫ E.morphism) M₁ T.frameIso₁ c w s) x m ∈ Scheme.fppfTopology x.base

/-- The cone test for a section holds exactly when its cone point sieve for the
conormal frame predicate is fppf covering. -/
theorem BigJFixedConeTest.holds_iff
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    {hX : IsSeparatedDMFiniteType X} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom X B} {E : RelativePerfectObstructionTheory p.left hX.1 hB.1}
    {r₁ r₀ : ℕ} {M₁ : StackFiniteLocallyFreeModule X.X}
    (T : BigJFixedConeTest hX hB p E r₁ r₀ M₁)
    (x : X.X.toSchPseudofunctor.CoGrothendieck) (m : M₁.carrier.val.obj (op x)) :
    T.holds x m ↔ conePointSieve T.δ (fun c _ w s =>
      IsConormalFrame hX.1 hB.1 E.presentation T.P.differential
        (T.P.iso.hom ≫ E.morphism) M₁ T.frameIso₁ c w s) x m ∈ Scheme.fppfTopology x.base :=
  Iff.rfl

end HodgeAtoms
