module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u

variable {k : Type u} [Field k] {r : ℕ} (F : AffineEquivariantDMStack k r)
  (N : StackFiniteLocallyFreeModule (stackActionQuotient
    (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F.stack F.action).X)

/-- On a class pushed forward from the rank-s locus this operator caps by c_s
on that locus before pushing forward. -/
theorem localizedRankwiseTopChernCap_push (s : ℕ)
    (x : LocalizedEquivariantChow (equivariantRankLocus F N s).locus) :
    let L := equivariantRankLocus F N s
    let push := localizedEquivariantChowPushforward L.locus F L.inclusion L.proper
    localizedRankwiseTopChernCap F N (push x) =
      push (localizedEquivariantChernCap L.locus
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap L.locus F L.inclusion) N) s x) := by
  intro L push
  let A := LinearEquiv.ofBijective _ (localizedRankLocusChowDecomposition F N)
  have h : A.symm (push x) =
      DirectSum.lof (Localization (equivariantChowDenominators.{u} r)) ℕ
        (fun s => LocalizedEquivariantChow (equivariantRankLocus F N s).locus) s x :=
    (LinearEquiv.symm_apply_eq A).2 (DirectSum.toModule_lof _ (φ := fun s =>
      localizedEquivariantChowPushforward (equivariantRankLocus F N s).locus F
        (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper) s x).symm
  exact (congrArg (DirectSum.toModule (Localization (equivariantChowDenominators.{u} r)) ℕ
    (LocalizedEquivariantChow F) (fun s =>
      (localizedEquivariantChowPushforward (equivariantRankLocus F N s).locus F
        (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper).comp
        (localizedEquivariantChernCap (equivariantRankLocus F N s).locus
          (stackFiniteLocallyFree_pullback (equivariantQuotientMap
            (equivariantRankLocus F N s).locus F (equivariantRankLocus F N s).inclusion) N) s)))
    h).trans (DirectSum.toModule_lof (Localization (equivariantChowDenominators.{u} r)) (φ := fun s =>
      (localizedEquivariantChowPushforward (equivariantRankLocus F N s).locus F
        (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper).comp
        (localizedEquivariantChernCap (equivariantRankLocus F N s).locus
          (stackFiniteLocallyFree_pullback (equivariantQuotientMap
            (equivariantRankLocus F N s).locus F (equivariantRankLocus F N s).inclusion) N) s)) s x)

end HodgeAtoms
