module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.RingTheory.PicardGroup

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] (r : ℕ)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- For the trivial action of the split torus of rank `r` on a separated finite-type
Deligne–Mumford stack `F` over a field, the ordinary rational Chow class of degree `v` pulled
back to the mixed space of a stable good pair of dimension `n`: flat pullback along the
projection `F × B → F` reindexed to degree `v + n - r` when `r ≤ n`, and zero otherwise. -/
@[blueprint "trivial_mixed_stage_chow_pullback"]
def trivialMixedStageChowPullback (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (v : ℤ) (a : EdidinGrahamStablePair (K := k) r v
      (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension) :
    rationalChowGroup (StackOver.ofSlice F.val F.property.1 F.property.2).X v →ₗ[ℚ]
      rationalChowGroup (a.mixed (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X (v + a.pair.dimension - r) := by
  classical
  let M : AffineEquivariantDMStack k r :=
    ⟨F, trivialCoherentAction (yonedaGrp.obj Tgrp) F.val, hF⟩
  let q := stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)
  let p := trivialActionMixedProjection r F hdesc a
  have hX : IsSeparatedDMFiniteType (a.mixed q) := (M.comparisons v).mixedDM a
  have hflat : IsFlatMorphismDMStacks p.left :=
    (trivialActionMixedStageProjection r F hF hdesc a).2.1
  have hdim : IsPureRelativeDimensionDMStacks p.left (a.pair.dimension - r) :=
    (trivialActionMixedStageProjection r F hF hdesc a).2.2.1
  by_cases hd : r ≤ a.pair.dimension
  · exact (rationalChowReindex (by rw [Nat.cast_sub hd]; ring)).comp
      (rationalChowFlatPullback (X := a.mixed q)
        (Y := StackOver.ofSlice F.val F.property.1 F.property.2) hX hF p hflat
        (a.pair.dimension - r) hdim v)
  · exact 0

end HodgeAtoms.Stack
