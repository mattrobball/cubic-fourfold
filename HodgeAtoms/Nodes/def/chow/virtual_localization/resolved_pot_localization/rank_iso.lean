module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.rank_projection
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u

/-- Isomorphic bundles induce the same rankwise cap, even if their chosen
rank loci are different presentations. Use the rank loci of the first bundle
as tests for both operators. -/
theorem localizedRankwiseTopChernCap_eq_of_carrierIso {k : Type u} [Field k] {r : ℕ}
    (F : AffineEquivariantDMStack k r)
    (A B : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F.stack F.action).X)
    (e : A.carrier ≅ B.carrier) :
    localizedRankwiseTopChernCap F A = localizedRankwiseTopChernCap F B := by
  let R := Localization (equivariantChowDenominators.{u} r)
  let L := equivariantRankLocus F A
  let M := fun s => LocalizedEquivariantChow (L s).locus
  let push : ∀ s, M s →ₗ[R] LocalizedEquivariantChow F := fun s =>
    localizedEquivariantChowPushforward (L s).locus F (L s).inclusion (L s).proper
  let P := DirectSum.toModule R ℕ (LocalizedEquivariantChow F) push
  have h : (localizedRankwiseTopChernCap F A).comp P =
      (localizedRankwiseTopChernCap F B).comp P := by
    apply DirectSum.linearMap_ext
    intro s
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, P, DirectSum.toModule_lof]
    let q := equivariantQuotientMap (L s).locus F (L s).inclusion
    let e' := stackFiniteLocallyFree_pullbackCarrierIso q e
    have hb : ∀ y, ∀ t : y.base, ((stackFiniteLocallyFree_pullback q B).pullback y).rank t = s :=
      fun y t => (stackFiniteLocallyFree_rank_eq_of_iso e' y t).symm.trans ((L s).rank_eq y t)
    have hc := localizedEquivariantChernCap_eq_of_carrierIso (L s).locus
      (stackFiniteLocallyFree_pullback q A) (stackFiniteLocallyFree_pullback q B)
      s (L s).rank_eq hb e' s
    refine (localizedRankwiseTopChernCap_push F A s x).trans ?_
    refine Eq.trans ?_ (localizedRankwiseTopChernCap_pushforward_of_rank
      (L s).locus F (L s).inclusion (L s).proper B s hb x).symm
    exact congrArg (push s) (LinearMap.congr_fun hc x)
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (localizedRankLocusChowDecomposition F A).2 z
  exact LinearMap.congr_fun h w

end HodgeAtoms
