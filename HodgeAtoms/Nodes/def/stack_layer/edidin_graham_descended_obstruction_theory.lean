module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

-- Trivial action of a group object on the terminal point over a scheme.
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) Point

/-- Globally presented relative perfect obstruction theories on the mixed and comparison
spaces, with base-change identifications of the obstruction arrows along both projections. -/
@[blueprint "edidin_graham_descended_obstruction_theory"]
structure EdidinGrahamCompatibleObstructionTheories
    {t : ℕ} {v d : ℤ} {Q : StackOver S} {q : StackOver.Hom Q (BT t)}
    (D : EdidinGrahamRelativeMixedSpaces q) (h : EdidinGrahamChowComparisons q v d)
    (b : ℤ) (r₁ r₀ : ℕ) : Type (u + 2) where
  diagram : EdidinGrahamRelativeMixedDiagram D v d
  stageBase (a : EdidinGrahamStablePair (K := K) t v d) :
    SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) (b + a.pair.dimension - t)
  commonBase (a c : EdidinGrahamStablePair (K := K) t v d) :
    SmoothAlgebraicStackOfDimension (a.common c D.baseAction)
      (b + a.pair.dimension - t + c.pair.dimension)
  stage (a : EdidinGrahamStablePair (K := K) t v d) :
    RelativePerfectObstructionTheory (diagram.stage a).left (h.mixedDM a).1 (stageBase a).1
  common (a c : EdidinGrahamStablePair (K := K) t v d) :
    RelativePerfectObstructionTheory (diagram.common a c).left (h.comparisonDM a c).1
      (commonBase a c).1
  stageRanks (a : EdidinGrahamStablePair (K := K) t v d) : (stage a).HasRanks r₁ r₀
  commonRanks (a c : EdidinGrahamStablePair (K := K) t v d) : (common a c).HasRanks r₁ r₀
  fstPullback (a c : EdidinGrahamStablePair (K := K) t v d) :
    (stage a).Pullback (common a c) (a.commonFst c q).left
      (a.commonFst c D.baseAction).left (diagram.fstCell a c)
  sndPullback (a c : EdidinGrahamStablePair (K := K) t v d) :
    (stage c).Pullback (common a c) (a.commonSnd c q).left
      (a.commonSnd c D.baseAction).left (diagram.sndCell a c)

end HodgeAtoms.Stack
