module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.trivial_mixed_stage_chow_pullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] (r : ℕ)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The ordinary-to-equivariant Chow map for the trivial action of the split torus of rank `r`
on a separated finite-type Deligne–Mumford stack `F` over a field. For nonempty `F`, pull an
ordinary class back to the mixed space of the standard stable pair and invert the evaluation
isomorphism there; on the empty stack it is zero. -/
@[blueprint "trivial_equivariant_chow_lift"]
def trivialEquivariantChowLift (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (v : ℤ) :
    rationalChowGroup (StackOver.ofSlice F.val F.property.1 F.property.2).X v →ₗ[ℚ]
      EquivariantChowGroup
        (⟨F, trivialCoherentAction (yonedaGrp.obj Tgrp) F.val, hF⟩ :
          AffineEquivariantDMStack k r) v := by
  classical
  by_cases h : Nonempty (GeometricPoint (StackOver.ofSlice F.val F.property.1 F.property.2).X)
  · let d := (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension
    let a : EdidinGrahamStablePair (K := k) r v d :=
      mkStandardStablePair v d (d - v + 1).toNat (by omega)
    exact (equivariantChowEval
        (⟨F, trivialCoherentAction (yonedaGrp.obj Tgrp) F.val, hF⟩ :
          AffineEquivariantDMStack k r) v h a).symm.toLinearMap.comp
      (trivialMixedStageChowPullback r F hF hdesc v a)
  · exact 0

end HodgeAtoms.Stack
