module

public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The virtual classes of a compatible family in a lower degree have equal pullbacks to
the common space of two pairs, for pullbacks from any comparison data at the higher degree. -/
theorem existsUnique_class_of_lowerFamily_compat {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {r₁ r₀ : ℕ} {i v : ℤ} (hi : i ≤ v)
    (hv : v = 0 + (r₀ : ℤ) - r₁)
    {D : EdidinGrahamRelativeMixedSpaces (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action)}
    (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons i) 0 r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses A)
    (h : EdidinGrahamChowComparisons (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action) v X.toStackOver.chowDimension)
    (a b : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension) :
    h.fstPullback ⟨a.codim, lt_of_le_of_lt (sub_le_sub_left hi _) a.stableRange, a.pair, a.classifying, a.classifies⟩ ⟨b.codim, lt_of_le_of_lt (sub_le_sub_left hi _) b.stableRange, b.pair, b.classifying, b.classifies⟩ (rationalChowReindex (X := (a.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action)).X) (show (0 + (a.pair.dimension : ℤ) - r) + (r₀ : ℤ) - r₁ = v + a.pair.dimension - r by omega) (behrendFantechiVirtualClass ((X.comparisons i).mixedDM a) (A.stageBase a) (A.diagram.stage a) (A.stage a) (H.stage a))) =
      h.sndPullback ⟨a.codim, lt_of_le_of_lt (sub_le_sub_left hi _) a.stableRange, a.pair, a.classifying, a.classifies⟩ ⟨b.codim, lt_of_le_of_lt (sub_le_sub_left hi _) b.stableRange, b.pair, b.classifying, b.classifies⟩ (rationalChowReindex (X := (b.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action)).X) (show (0 + (b.pair.dimension : ℤ) - r) + (r₀ : ℤ) - r₁ = v + b.pair.dimension - r by omega) (behrendFantechiVirtualClass ((X.comparisons i).mixedDM b) (A.stageBase b) (A.diagram.stage b) (A.stage b) (H.stage b))) := by
  classical
  let q := stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
    X.stack X.action
  let castPair : ∀ a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension,
      EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension :=
    fun a => ⟨a.codim, lt_of_le_of_lt (sub_le_sub_left hi _) a.stableRange, a.pair,
      a.classifying, a.classifies⟩
  let w : ∀ a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension,
      rationalChowGroup (a.mixed q).X (v + a.pair.dimension - r) :=
    fun a => rationalChowReindex (X := (a.mixed q).X)
      (show (0 + (a.pair.dimension : ℤ) - r) + (r₀ : ℤ) - r₁ =
        v + a.pair.dimension - r by omega)
      (behrendFantechiVirtualClass ((X.comparisons i).mixedDM a) (A.stageBase a)
        (A.diagram.stage a) (A.stage a) (H.stage a))
  have hdima : (castPair a).pair.dimension = a.pair.dimension := rfl
  have hdimb : (castPair b).pair.dimension = b.pair.dimension := rfl
  let x := behrendFantechiVirtualClass ((X.comparisons i).comparisonDM a b)
    (A.commonBase a b) (A.diagram.common a b) (A.common a b) (H.common a b)
  have first := behrendFantechiVirtualClass_smoothBaseChange
    ((X.comparisons i).mixedDM a) ((X.comparisons i).comparisonDM a b) (A.stageBase a)
    (A.commonBase a b) (A.diagram.stage a) (A.diagram.common a b) (a.commonFst b q)
    (a.commonFst b D.baseAction) (A.diagram.fstCell a b) (H.fstCartesian a b)
    (H.fstSmooth a b) ((X.comparisons i).fstFlat a b) ((X.comparisons i).fstDim a b) rfl
    (A.stage a) (A.common a b) (A.fstPullback a b) (H.stage a) (H.common a b)
  have second := behrendFantechiVirtualClass_smoothBaseChange
    ((X.comparisons i).mixedDM b) ((X.comparisons i).comparisonDM a b) (A.stageBase b)
    (A.commonBase a b) (A.diagram.stage b) (A.diagram.common a b) (a.commonSnd b q)
    (a.commonSnd b D.baseAction) (A.diagram.sndCell a b) (H.sndCartesian a b)
    (H.sndSmooth a b) ((X.comparisons i).sndFlat a b) ((X.comparisons i).sndDim a b)
    (by omega) (A.stage b) (A.common a b) (A.sndPullback a b) (H.stage b) (H.common a b)
  have firstShifted : h.fstPullback (castPair a) (castPair b) (w a) =
      rationalChowReindex (X := (a.common b q).X) (by omega) x := by
    change rationalChowReindex rfl
      (rationalChowFlatPullback ((X.comparisons i).comparisonDM a b)
        ((X.comparisons i).mixedDM a) (a.commonFst b q)
        ((X.comparisons i).fstFlat a b) b.pair.dimension
        ((X.comparisons i).fstDim a b) _ (w a)) = _
    exact (shiftedChowFlatPullback _ _ _ _ _ _ (by omega) rfl (by omega) (by omega)
      (behrendFantechiVirtualClass ((X.comparisons i).mixedDM a) (A.stageBase a)
        (A.diagram.stage a) (A.stage a) (H.stage a))).trans
      (congrArg (rationalChowReindex (X := (a.common b q).X) (by omega)) first)
  have secondShifted : h.sndPullback (castPair a) (castPair b) (w b) =
      rationalChowReindex (X := (a.common b q).X) (by omega) x := by
    exact (shiftedChowFlatPullback ((X.comparisons i).comparisonDM a b)
      ((X.comparisons i).mixedDM b) (a.commonSnd b q)
      ((X.comparisons i).sndFlat a b) a.pair.dimension ((X.comparisons i).sndDim a b)
      (by omega) (by omega) (by omega) (by omega)
      (behrendFantechiVirtualClass ((X.comparisons i).mixedDM b) (A.stageBase b)
        (A.diagram.stage b) (A.stage b) (H.stage b))).trans
      (congrArg (rationalChowReindex (X := (a.common b q).X) (by omega)) second)
  exact firstShifted.trans secondShifted.symm

end HodgeAtoms
