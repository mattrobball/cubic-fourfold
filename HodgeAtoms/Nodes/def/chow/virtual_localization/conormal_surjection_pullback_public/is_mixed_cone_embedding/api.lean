module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A mixed cone embedding for `q` at a good pair `a` is induced by `q` for some 2-isomorphism
of the mixed quotient square. -/
theorem isMixedConeEmbedding_exists_isInducedBy {F X : AffineEquivariantDMStack k r}
    {i : F.action.action ⟶ X.action.action}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    {q : StackConormalSurjection (equivariantQuotientMap F X i) N}
    {s : ℕ} {v : ℤ} {a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension}
    {stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)}
    {G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a stable).toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N)}
    (hG : IsMixedConeEmbedding q (s := s) a stable G) :
    ∃ cell, G.IsInducedBy (a.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left
      cell q :=
  ⟨_, hG⟩

end HodgeAtoms.Stack
