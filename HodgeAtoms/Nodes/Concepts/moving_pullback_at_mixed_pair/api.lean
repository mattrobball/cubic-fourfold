module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair
import all HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Evaluating the moving pullback at the shifted pair recovers, up to the degree
reindexing of the definition, the ordinary normal-cone virtual pullback of the evaluated
class. -/
theorem movingPullbackAtMixedPair_eval_apply {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (N₀ : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (s : ℕ) (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM
        ⟨a.codim, stable, a.pair, a.classifying, a.classifies⟩) s
      (stackFiniteLocallyFree_pullback
        ((⟨a.codim, stable, a.pair, a.classifying, a.classifies⟩ :
          EdidinGrahamStablePair (K := k) r (v - (s : ℤ)) F.toStackOver.chowDimension).toQuotient
          (stackActionQuotientForget Tgrp F.stack F.action)).left N₀))
    (x : EquivariantChowGroup X v) :
    equivariantChowEval F (v - (s : ℤ)) hF
        ⟨a.codim, stable, a.pair, a.classifying, a.classifies⟩
        (movingPullbackAtMixedPair F X i N₀ s v hX hF a stable G x) =
      rationalChowReindex
        (show v + a.pair.dimension - (r : ℤ) - (s : ℤ) =
          v - (s : ℤ) + a.pair.dimension - (r : ℤ) by ring)
        (normalConeBundleVirtualPullback G ((X.comparisons v).mixedDM a)
          (v + a.pair.dimension - r) (equivariantChowEval X v hX a x)) := by
  unfold movingPullbackAtMixedPair
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] <;> rfl

end HodgeAtoms.Stack
