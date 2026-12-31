module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change_public.behrendFantechiVirtualClass_smoothBaseChange
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.shiftedChowFlatPullback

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



/-- The relative Behrend–Fantechi classes of the compatible obstruction theories form a
compatible family in the split-torus equivariant Chow group. -/
@[blueprint "equivariant_virtual_fundamental_class"]
def tequivariantVirtualFundamentalClass
    (degree : v = b + (r₀ : ℤ) - r₁)
    (F : EdidinGrahamCompatibleObstructionTheories D h b r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses F) :
    edidinGrahamEquivariantChowGroup h := by
  let virtual (a : EdidinGrahamStablePair (K := K) t v d) :=
    behrendFantechiVirtualClass (h.mixedDM a) (F.stageBase a) (F.diagram.stage a) (F.stage a) (H.stage a)
  let stage (a : EdidinGrahamStablePair (K := K) t v d) :
      rationalChowGroup (a.mixed q).X (v + a.pair.dimension - t) :=
    rationalChowReindex (X := (a.mixed q).X)
      (show b + a.pair.dimension - t + (r₀ : ℤ) - r₁ =
          v + a.pair.dimension - t by linarith [degree]) (virtual a)
  refine ⟨stage, ?_⟩
  intro a c
  let x := behrendFantechiVirtualClass (h.comparisonDM a c) (F.commonBase a c)
    (F.diagram.common a c) (F.common a c) (H.common a c)
  have first := behrendFantechiVirtualClass_smoothBaseChange (h.mixedDM a) (h.comparisonDM a c)
    (F.stageBase a) (F.commonBase a c) (F.diagram.stage a) (F.diagram.common a c)
    (a.commonFst c q) (a.commonFst c D.baseAction) (F.diagram.fstCell a c)
    (H.fstCartesian a c) (H.fstSmooth a c) (h.fstFlat a c) (h.fstDim a c) rfl
    (F.stage a) (F.common a c) (F.fstPullback a c) (H.stage a) (H.common a c)
  have second := behrendFantechiVirtualClass_smoothBaseChange (h.mixedDM c) (h.comparisonDM a c)
    (F.stageBase c) (F.commonBase a c) (F.diagram.stage c) (F.diagram.common a c)
    (a.commonSnd c q) (a.commonSnd c D.baseAction) (F.diagram.sndCell a c)
    (H.sndCartesian a c) (H.sndSmooth a c) (h.sndFlat a c) (h.sndDim a c)
    (by linarith [degree])
    (F.stage c) (F.common a c) (F.sndPullback a c) (H.stage c) (H.common a c)
  have firstShifted : h.fstPullback a c (stage a) =
      rationalChowReindex (X := (a.common c q).X) (by linarith [degree]) x := by
    change rationalChowReindex rfl
        (rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a)
          (a.commonFst c q) (h.fstFlat a c) c.pair.dimension (h.fstDim a c) _ (stage a)) = _
    exact (shiftedChowFlatPullback _ _ _ _ _ _
      (by linarith [degree]) rfl (by linarith [degree]) (by linarith [degree]) (virtual a)).trans
      (congrArg (rationalChowReindex (X := (a.common c q).X) (by linarith [degree])) first)
  have secondShifted : h.sndPullback a c (stage c) =
      rationalChowReindex (X := (a.common c q).X) (by linarith [degree]) x := by
    exact (shiftedChowFlatPullback
      (h.comparisonDM a c) (h.mixedDM c) (a.commonSnd c q)
      (h.sndFlat a c) a.pair.dimension (h.sndDim a c)
      (by linarith [degree]) (by linarith [degree]) (by linarith [degree])
      (by linarith [degree]) (virtual c)).trans
      (congrArg (rationalChowReindex (X := (a.common c q).X) (by linarith [degree])) second)
  exact firstShifted.trans secondShifted.symm

end HodgeAtoms.Stack
