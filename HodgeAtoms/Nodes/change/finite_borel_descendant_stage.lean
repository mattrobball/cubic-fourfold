module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Stack

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X
local notation "Rep" P => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- The geometric inputs of the abstract finite-stage descendant calculation, with its
insertion space, base, marking count and represented degree classes fixed. -/
@[blueprint "finite_borel_descendant_stage"]
structure FiniteBorelDescendantStage (C : Type*) (n a b : ℕ) (Y B : TopCat) where
  [hausdorff : T2Space B]
  [charts : ChartedSpace (Fin b → ℝ) B]
  [compact : CompactSpace B]
  orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b
  P : Over S
  [integral : AlgebraicGeometry.IsIntegral P.left]
  [noetherian : IsLocallyNoetherian P.left]
  [projective : IsProjective P.hom]
  [finiteType : LocallyOfFiniteType (P.left ↘ S)]
  p : TopCat.of (ComplexPoint P) ⟶ B
  pr : Fin n → (TopCat.of (ComplexPoint P) ⟶ Y)
  M : C → StackOver S
  hM : ∀ c, DM (M c)
  E : C → StackOver S
  hE : ∀ c, DM (E c)
  bundle : ∀ c, StackOver.Hom (E c) (M c)
  flat : ∀ c, IsFlatMorphismDMStacks (bundle c).left
  rank : C → ℕ
  pureDim : ∀ c, IsPureRelativeDimensionDMStacks (bundle c).left (rank c)
  v : C → ℤ
  homotopy : ∀ c, Function.Bijective
    (rationalChowFlatPullback (hE c) (hM c) (bundle c) (flat c) (rank c) (pureDim c) (v c + a))
  cone : ∀ c, rationalChowGroup (E c).X ((v c + a) + rank c)
  psi : ∀ c, Fin n → ∀ t : ℤ,
    rationalChowGroup (M c).X t →ₗ[ℚ] rationalChowGroup (M c).X (t - 1)
  hP : DM (Rep P)
  ev : ∀ c, StackOver.Hom (M c) (Rep P)
  proper : ∀ c, IsProperMorphismDMStacks (hM c) hP (ev c)

end HodgeAtoms
