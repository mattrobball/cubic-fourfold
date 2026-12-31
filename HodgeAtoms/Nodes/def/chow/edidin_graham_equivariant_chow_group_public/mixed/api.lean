module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import all HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))

/-- The projection of a mixed space to the quotient is the first projection of the fibre
product with the classifying map. -/
theorem EdidinGrahamStablePair.toQuotient_def {t : ℕ} {v d : ℤ} {Q : StackOver S}
    (a : EdidinGrahamStablePair (K := K) t v d) (q : StackOver.Hom Q (BT t)) :
    a.toQuotient q = StackOver.twoFibreProductFst q a.classifying := by
  rfl

/-- The first comparison pullback is flat pullback along the first projection from the
common mixed space. -/
theorem EdidinGrahamChowComparisons.fstPullback_def {t : ℕ} {v d : ℤ} {Q : StackOver S}
    {q : StackOver.Hom Q (BT t)} (h : EdidinGrahamChowComparisons q v d)
    (a b : EdidinGrahamStablePair (K := K) t v d) :
    h.fstPullback a b =
      rationalChowFlatPullback (h.comparisonDM a b) (h.mixedDM a)
        (a.commonFst b q) (h.fstFlat a b) b.pair.dimension (h.fstDim a b) _ := by
  rfl

/-- The second comparison pullback is flat pullback along the second projection from the
common mixed space, reindexed to the first pullback's target degree. -/
theorem EdidinGrahamChowComparisons.sndPullback_def {t : ℕ} {v d : ℤ} {Q : StackOver S}
    {q : StackOver.Hom Q (BT t)} (h : EdidinGrahamChowComparisons q v d)
    (a b : EdidinGrahamStablePair (K := K) t v d) :
    h.sndPullback a b =
      (rationalChowReindex (by ring)).comp
        (rationalChowFlatPullback (h.comparisonDM a b) (h.mixedDM b)
          (a.commonSnd b q) (h.sndFlat a b) a.pair.dimension (h.sndDim a b) _) := by
  rfl

end HodgeAtoms.Stack
