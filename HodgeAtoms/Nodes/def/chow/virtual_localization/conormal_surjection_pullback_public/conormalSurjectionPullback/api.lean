module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The conormal pullback vanishes when the source stack has no geometric point. -/
theorem conormalSurjectionPullback_eq_zero_of_source_empty
    {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (v : ℤ) (hX : ¬ Nonempty (GeometricPoint X.toStackOver.X)) :
    conormalSurjectionPullback i hi q s hN v = 0 := by
  classical
  unfold conormalSurjectionPullback
  exact dif_neg hX

/-- Reusing a mixed normal cone embedding at the same underlying good pair in another
degree. -/
theorem isMixedConeEmbedding_shift_degree
    {F X : AffineEquivariantDMStack k r} {i : F.action.action ⟶ X.action.action}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    {s : ℕ} {v v' : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (hc' : X.toStackOver.chowDimension - v' < (a.codim : ℤ))
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (stable' : F.toStackOver.chowDimension - (v' - (s : ℤ)) < (a.codim : ℤ))
    (G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a stable).toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N))
    (hG : IsMixedConeEmbedding q (s := s) a stable G) :
    IsMixedConeEmbedding q (s := s)
      (⟨a.codim, hc', a.pair, a.classifying, a.classifies⟩ :
        EdidinGrahamStablePair (K := k) r v' X.toStackOver.chowDimension) stable' G :=
  hG

/-- The conormal pullback vanishes when the target stack has no geometric point. -/
theorem conormalSurjectionPullback_eq_zero_of_target_empty
    {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (v : ℤ) (hF : ¬ Nonempty (GeometricPoint F.toStackOver.X)) :
    conormalSurjectionPullback i hi q s hN v = 0 := by
  classical
  haveI : Subsingleton (EquivariantChowGroup F (v - (s : ℤ))) :=
    equivariantChowGroup_subsingleton F (v - (s : ℤ)) hF
  exact Subsingleton.elim _ _

end HodgeAtoms.Stack
