module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bundle_rank_partition
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u v

/-- The two components are computed by restriction and pushforward. -/
@[blueprint "stack_clopen_chern_todd_def"]
theorem stackClopenChernTodd_def
    {k : Type u} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    {hY : IsSeparatedDMFiniteType Y}
    {ι : Type v} {F : ι → StackFiniteLocallyFreeModule Y.X}
    (P : StackBundleRankPartition Y hY F) (i : ι) (j : ℕ) (m : ℤ) :
    stackClopenChernTodd P i j m = (
      ∑ a : Fin P.size,
        let U := (P.partition.piece a).toStackOver Y
        let r := (P.partition.piece a).inclusionOver Y
        let W := stackFiniteLocallyFree_pullback r.left (F i)
        let res : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X m :=
          Eq.mp (congrArg (fun n => rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X n)
            (show m + ((0 : ℕ) : ℤ) = m from add_zero m))
            (rationalChowFlatPullback (P.good a) hY r (P.flat a) 0 (P.relDim a) m)
        let push := chowProperPushforward k (m - (j : ℤ)) (P.good a) hY r (P.proper a)
        let ops := dmStackChernCharacter U (P.good a)
        ((push.comp ((ops.1 W (P.rank i a) (P.hasRank i a) j m).comp res)),
          push.comp ((ops.2.1 W (P.rank i a) (P.hasRank i a) j m).comp res))) := by
  rfl

end HodgeAtoms.Stack
