module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Evaluate, apply the ordinary cone embedding at a common rank-s mixed
stage, and invert evaluation in the shifted degree. -/
@[blueprint "moving_pullback_at_mixed_pair"]
def movingPullbackAtMixedPair (F X : AffineEquivariantDMStack k r)
    (i : F.action.action ⟶ X.action.action)
    (N₀ : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (s : ℕ) (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)) :
    let b : EdidinGrahamStablePair (K := k) r (v - (s : ℤ)) F.toStackOver.chowDimension :=
      ⟨a.codim, stable, a.pair, a.classifying, a.classifies⟩
    let qF := stackActionQuotientForget Tgrp F.stack F.action
    let w := stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i
    let N := stackFiniteLocallyFree_pullback (b.toQuotient qF).left N₀
    NormalConeEmbeddingInBundle w ((F.comparisons (v - (s : ℤ))).mixedDM b) s N →
      (EquivariantChowGroup X v →ₗ[ℚ] EquivariantChowGroup F (v - (s : ℤ))) := by
  intro b qF w N G
  let gys := normalConeBundleVirtualPullback G ((X.comparisons v).mixedDM a)
    (v + a.pair.dimension - r)
  have hdeg : v + a.pair.dimension - r - (s : ℤ) =
      v - (s : ℤ) + b.pair.dimension - r := by
    change v + (a.pair.dimension : ℤ) - (r : ℤ) - (s : ℤ) =
      v - (s : ℤ) + (a.pair.dimension : ℤ) - (r : ℤ)
    ring
  exact (equivariantChowEval F _ hF b).symm.toLinearMap.comp
    ((rationalChowReindex hdeg).comp (gys.comp (equivariantChowEval X v hX a).toLinearMap))

end HodgeAtoms.Stack
