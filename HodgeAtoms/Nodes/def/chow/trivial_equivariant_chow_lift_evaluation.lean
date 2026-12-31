module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
import HodgeAtoms.Nodes.«def».chow.trivial_mixed_stage_chow_pullback_compatible
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] (r : ℕ)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- At every stable good pair, the ordinary-to-equivariant lift of an ordinary class for a
trivial torus action evaluates to the flat mixed-stage pullback of that class. -/
@[blueprint "trivial_equivariant_chow_lift_evaluation"]
theorem trivialEquivariantChowLift_evaluation (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (v : ℤ) (a : EdidinGrahamStablePair (K := k) r v
      (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension)
    (x : rationalChowGroup (StackOver.ofSlice F.val F.property.1 F.property.2).X v) :
    (trivialEquivariantChowLift r F hF hdesc v x).val a =
      trivialMixedStageChowPullback r F hF hdesc v a x := by
  classical
  by_cases h : Nonempty (GeometricPoint (StackOver.ofSlice F.val F.property.1 F.property.2).X)
  · let M : AffineEquivariantDMStack k r :=
      ⟨F, trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
        F.val, hF⟩
    let y : EquivariantChowGroup M v :=
      ⟨fun b => trivialMixedStageChowPullback r F hF hdesc v b x, by
        unfold EquivariantChowGroup
        rw [if_pos h]
        exact fun b c => trivialMixedStageChowPullback_compatible r F hF hdesc v b c x⟩
    have hy : trivialEquivariantChowLift r F hF hdesc v x = y := by
      unfold trivialEquivariantChowLift
      rw [dif_pos h]
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
      rfl
    rw [hy]
  · haveI := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ h
    haveI := rationalChowGroup_subsingleton_of_isEmpty
      (StackOver.ofSlice F.val F.property.1 F.property.2).X v
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    simp

end HodgeAtoms.Stack
