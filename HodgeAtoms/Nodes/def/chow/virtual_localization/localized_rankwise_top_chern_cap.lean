module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u

variable {k : Type u} [Field k] {r : ℕ} (F : AffineEquivariantDMStack k r)
  (N : StackFiniteLocallyFreeModule (stackActionQuotient
    (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F.stack F.action).X)

local notation "L" s => equivariantRankLocus F N s

/-- On each open and closed rank locus, cap with the Chern class in its rank and push
back to the whole stack. -/
@[blueprint "localized_rankwise_top_chern_cap"]
def localizedRankwiseTopChernCap : Module.End (Localization (equivariantChowDenominators.{u} r)) (LocalizedEquivariantChow F) :=
  let assemble := LinearEquiv.ofBijective _ (localizedRankLocusChowDecomposition F N)
  let cap := DirectSum.toModule (Localization (equivariantChowDenominators.{u} r)) ℕ (LocalizedEquivariantChow F) (fun s =>
    (localizedEquivariantChowPushforward (L s).locus F (L s).inclusion (L s).proper).comp
      (localizedEquivariantChernCap (L s).locus
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap (L s).locus F (L s).inclusion) N) s))
  cap.comp assemble.symm.toLinearMap

end HodgeAtoms
