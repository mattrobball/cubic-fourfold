module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory


public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- A conormal frame on a chart with affine ambient scheme for the given dual presentation. -/
structure BigJFixedFrame
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    {hX : IsSeparatedDMFiniteType X} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom X B} {E : RelativePerfectObstructionTheory p.left hX.1 hB.1}
    {r₁ r₀ : ℕ} {M : StackFiniteLocallyFreeModule X.X}
    (T : BigJFixedConeTest hX hB p E r₁ r₀ M) where
  c : RelativeConeEmbeddingChart p.left
  affine : IsAffine c.P
  n : ℕ
  w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)
  s : Fin n → M.carrier.val.obj (op c.point)
  good : IsConormalFrame hX.1 hB.1 E.presentation T.P.differential
    (T.P.iso.hom ≫ E.morphism) M T.frameIso₁ c w s

/-- There is a map into the chart on which the given section solves the cone equation. -/
def BigJFixedFrame.Solves
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    {hX : IsSeparatedDMFiniteType X} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom X B} {E : RelativePerfectObstructionTheory p.left hX.1 hB.1}
    {r₁ r₀ : ℕ} {M : StackFiniteLocallyFreeModule X.X}
    {T : BigJFixedConeTest hX hB p E r₁ r₀ M}
    (a : BigJFixedFrame T) (z : X.X.toSchPseudofunctor.CoGrothendieck)
    (m : M.carrier.val.obj (op z)) : Prop :=
  ∃ φ : z ⟶ a.c.point, ConePointEquationAt a.c a.w T.δ a.s φ m

end HodgeAtoms
