module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_descended_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

variable {t : ℕ} {Q : StackOver (Spec (CommRingCat.of K))}
  {q : StackOver.Hom Q
    (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))))}
  {v d b : ℤ} {r₁ r₀ : ℕ}
  {D : EdidinGrahamRelativeMixedSpaces q} {h : EdidinGrahamChowComparisons q v d}

/-- Geometric hypotheses for the relative cone construction on the mixed spaces and its
smooth base change to the pairwise comparison spaces. -/
structure EdidinGrahamVirtualConeHypotheses
    (F : EdidinGrahamCompatibleObstructionTheories D h b r₁ r₀) where
  stage (a : EdidinGrahamStablePair (K := K) t v d) :
    BehrendFantechiConeWitness (E := F.stage a) (h.mixedDM a) (F.stageBase a)
    (F.diagram.stage a) r₁ r₀
  common (a c : EdidinGrahamStablePair (K := K) t v d) :
    BehrendFantechiConeWitness (E := F.common a c) (h.comparisonDM a c)
    (F.commonBase a c) (F.diagram.common a c) r₁ r₀
  fstCartesian (a c : EdidinGrahamStablePair (K := K) t v d) :
    IsObstructionBaseChangeSquare (F.diagram.stage a) (F.diagram.common a c)
    (a.commonFst c q) (a.commonFst c D.baseAction) (F.diagram.fstCell a c)
  sndCartesian (a c : EdidinGrahamStablePair (K := K) t v d) :
    IsObstructionBaseChangeSquare (F.diagram.stage c) (F.diagram.common a c)
    (a.commonSnd c q) (a.commonSnd c D.baseAction) (F.diagram.sndCell a c)
  fstSmooth (a c : EdidinGrahamStablePair (K := K) t v d) :
    IsRepresentableWith (HoldsViaSome @Smooth) (a.commonFst c D.baseAction).left
  sndSmooth (a c : EdidinGrahamStablePair (K := K) t v d) :
    IsRepresentableWith (HoldsViaSome @Smooth) (a.commonSnd c D.baseAction).left



end HodgeAtoms.Stack
