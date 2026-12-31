module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.Modules.Sections

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory


variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- The bundle presenting the obstruction stack, its closed cone, and the compatibility
identifying the bundle quotient and closed cone with the relative intrinsic normal cone. -/
structure BehrendFantechiConePresentation
    {X B : StackOver S} {b : ℤ} (hX : DM X)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (r₁ r₀ : ℕ) : Type 2 where
  ambient : StackOver S
  cone : PresentationCompatibleClosedSubconeStack X ambient.X
  /-- The total stack of the degree -1 dual finite locally free bundle. -/
  bundle : StackOver S
  bundleDM : DM bundle
  quotient : StackOver.Hom bundle ambient
  projection : StackOver.Hom bundle X
  projectionFlat : IsFlatMorphismDMStacks projection.left
  projectionDim : IsPureRelativeDimensionDMStacks projection.left r₁
  obstructionRanks : E.HasRanks r₁ r₀
  /-- The flat-pullback bijection is from degree `b + r₀ - r₁` to degree `b + r₀`. -/
  homotopy : Function.Bijective
    (rationalChowFlatPullback bundleDM hX projection projectionFlat r₁ projectionDim
      (b + (r₀ : ℤ) - (r₁ : ℤ)))
  coneProjectionAgreement :
    Nonempty ((quotient.left ≫ cone.p :
      bundle.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ projection.left)
  translationQuotient :
    ∃ toX : StackOver.Hom ambient X,
      toX.left = cone.p ∧
        ChartwiseTranslationQuotient X ambient bundle toX projection
  chartwiseNormalCone :
    ∃ (atlas : SmoothAtlas B.X.toSchPseudofunctor)
      (normal : StackInGroupoids.{0})
      (normalProjection : StackInGroupoids.Hom normal X.X)
      (toAmbient : StackInGroupoids.Hom normal ambient.X)
      (toAmbientOver : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := normal.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (toAmbient.vcomp cone.p) normalProjection),
      ChartwiseNormalCone hB.1 atlas p.left ambient cone bundle quotient projection
        normal normalProjection toAmbient toAmbientOver



end HodgeAtoms.Stack
