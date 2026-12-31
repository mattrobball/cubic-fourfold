module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.trivial_mixed_stage_chow_pullback
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
import HodgeAtoms.Nodes.Concepts.flat_pullback_cycle_map_congr_two_iso
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] (r : ℕ)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- For a trivial torus action, the flat mixed-stage representatives of one ordinary class
at two stable good pairs agree after pullback to the common comparison space. -/
@[blueprint "trivial_mixed_stage_chow_pullback_compatible"]
theorem trivialMixedStageChowPullback_compatible
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (v : ℤ) (a b : EdidinGrahamStablePair (K := k) r v
      (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension)
    (x : rationalChowGroup (StackOver.ofSlice F.val F.property.1 F.property.2).X v) :
    (EquivariantDMStack.comparisons
        (⟨F, trivialCoherentAction (yonedaGrp.obj Tgrp) F.val, hF⟩ :
          AffineEquivariantDMStack k r) v).fstPullback a b
        (trivialMixedStageChowPullback r F hF hdesc v a x) =
      (EquivariantDMStack.comparisons
        (⟨F, trivialCoherentAction (yonedaGrp.obj Tgrp) F.val, hF⟩ :
          AffineEquivariantDMStack k r) v).sndPullback a b
        (trivialMixedStageChowPullback r F hF hdesc v b x) := by
  classical
  have hReindexFP : ∀ {X Y : StackOver (Spec (CommRingCat.of k))}
      (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
      (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
      (n : ℕ) (df : IsPureRelativeDimensionDMStacks f.left n)
      {m m' : ℤ} (e : m = m') (z : rationalChowGroup Y.X m),
      rationalChowFlatPullback hX hY f hf n df m' (rationalChowReindex e z) =
        rationalChowReindex (show m + (n : ℤ) = m' + (n : ℤ) by rw [e])
          (rationalChowFlatPullback hX hY f hf n df m z) := by
    intro X Y hX hY f hf n df m m' e z
    subst e
    rfl
  have hFPdim : ∀ {X Y : StackOver (Spec (CommRingCat.of k))}
      (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
      (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
      {n₁ n₂ : ℕ} (h : n₁ = n₂)
      (df₁ : IsPureRelativeDimensionDMStacks f.left n₁)
      (df₂ : IsPureRelativeDimensionDMStacks f.left n₂)
      (m : ℤ) (z : rationalChowGroup Y.X m),
      rationalChowReindex (show m + (n₂ : ℤ) = m + (n₁ : ℤ) by rw [← h])
          (rationalChowFlatPullback hX hY f hf n₂ df₂ m z) =
        rationalChowFlatPullback hX hY f hf n₁ df₁ m z := by
    intro X Y hX hY f hf n₁ n₂ h df₁ df₂ m z
    subst h
    rfl
  have hReindexReindex : ∀ {W : StackInGroupoids.{u}} {m₁ m₂ m₃ : ℤ}
      (e₁ : m₁ = m₂) (e₂ : m₂ = m₃) (z : rationalChowGroup W m₁),
      rationalChowReindex e₂ (rationalChowReindex e₁ z) =
        rationalChowReindex (e₁.trans e₂) z := by
    intro W m₁ m₂ m₃ e₁ e₂ z
    subst e₂; subst e₁; rfl
  by_cases ha : r ≤ a.pair.dimension <;> by_cases hb : r ≤ b.pair.dimension
  · -- Both dimensions at least `r`: both sides are the flat pullback of `x` along the
    -- 2-isomorphic composites from the common space to `F`.
    have hcomp := (EquivariantDMStack.comparisons
      (⟨F, trivialCoherentAction (yonedaGrp.obj Tgrp) F.val, hF⟩ :
        AffineEquivariantDMStack k r) v)
    have hXa : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))) := hcomp.mixedDM a
    have hXb : IsSeparatedDMFiniteType (b.mixed (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))) := hcomp.mixedDM b
    have hcommon : IsSeparatedDMFiniteType (a.common b (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))) := hcomp.comparisonDM a b
    have hflat_a : IsFlatMorphismDMStacks (trivialActionMixedProjection r F hdesc a).left :=
      (trivialActionMixedStageProjection r F hF hdesc a).2.1
    have hdim_a : IsPureRelativeDimensionDMStacks
        (trivialActionMixedProjection r F hdesc a).left (a.pair.dimension - r) :=
      (trivialActionMixedStageProjection r F hF hdesc a).2.2.1
    have hflat_b : IsFlatMorphismDMStacks (trivialActionMixedProjection r F hdesc b).left :=
      (trivialActionMixedStageProjection r F hF hdesc b).2.1
    have hdim_b : IsPureRelativeDimensionDMStacks
        (trivialActionMixedProjection r F hdesc b).left (b.pair.dimension - r) :=
      (trivialActionMixedStageProjection r F hF hdesc b).2.2.1
    have hrepr_a : trivialMixedStageChowPullback r F hF hdesc v a x =
        rationalChowReindex (show v + ((a.pair.dimension - r : ℕ) : ℤ) =
            v + (a.pair.dimension : ℤ) - (r : ℤ) by rw [Nat.cast_sub ha]; ring)
          (rationalChowFlatPullback hXa hF (trivialActionMixedProjection r F hdesc a) hflat_a
            (a.pair.dimension - r) hdim_a v x) := by
      unfold trivialMixedStageChowPullback
      rw [dif_pos ha]
      rfl
    have hrepr_b : trivialMixedStageChowPullback r F hF hdesc v b x =
        rationalChowReindex (show v + ((b.pair.dimension - r : ℕ) : ℤ) =
            v + (b.pair.dimension : ℤ) - (r : ℤ) by rw [Nat.cast_sub hb]; ring)
          (rationalChowFlatPullback hXb hF (trivialActionMixedProjection r F hdesc b) hflat_b
            (b.pair.dimension - r) hdim_b v x) := by
      unfold trivialMixedStageChowPullback
      rw [dif_pos hb]
      rfl
    obtain ⟨hfg₁, hfg₁d, hcomp₁⟩ := rationalChowFlatPullback_comp hcommon hXa hF
      (a.commonFst b (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)))
      (trivialActionMixedProjection r F hdesc a) (hcomp.fstFlat a b) hflat_a
      b.pair.dimension (a.pair.dimension - r) (hcomp.fstDim a b) hdim_a v
    obtain ⟨hfg₂, hfg₂d, hcomp₂⟩ := rationalChowFlatPullback_comp hcommon hXb hF
      (a.commonSnd b (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)))
      (trivialActionMixedProjection r F hdesc b) (hcomp.sndFlat a b) hflat_b
      a.pair.dimension (b.pair.dimension - r) (hcomp.sndDim a b) hdim_b v
    set fg₁ := Over.homMk ((a.commonFst b (stackActionQuotientForget Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left ≫
        (trivialActionMixedProjection r F hdesc a).left)
      (by rw [Category.assoc, Over.w (trivialActionMixedProjection r F hdesc a),
        Over.w (a.commonFst b (stackActionQuotientForget Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)))]) with hfg₁eq
    set fg₂ := Over.homMk ((a.commonSnd b (stackActionQuotientForget Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left ≫
        (trivialActionMixedProjection r F hdesc b).left)
      (by rw [Category.assoc, Over.w (trivialActionMixedProjection r F hdesc b),
        Over.w (a.commonSnd b (stackActionQuotientForget Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)))]) with hfg₂eq
    have hdimEq : (a.pair.dimension - r) + b.pair.dimension =
        (b.pair.dimension - r) + a.pair.dimension := by omega
    have hfg₂d' : IsPureRelativeDimensionDMStacks fg₂.left
        ((a.pair.dimension - r) + b.pair.dimension) := by
      rw [hdimEq]; exact hfg₂d
    have cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.common b (stackActionQuotientForget Tgrp F
            (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X.toSchPseudofunctor)
          (G := (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor))
        fg₁.left fg₂.left := by
      have hfst : (a.commonFst b (stackActionQuotientForget Tgrp F
            (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left =
          TauCeti.Stack.twoFiberProduct.fst
            (a.toQuotient (stackActionQuotientForget Tgrp F
              (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left
            (b.toQuotient (stackActionQuotientForget Tgrp F
              (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left := rfl
      have hsnd : (a.commonSnd b (stackActionQuotientForget Tgrp F
            (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left =
          TauCeti.Stack.twoFiberProduct.snd
            (a.toQuotient (stackActionQuotientForget Tgrp F
              (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left
            (b.toQuotient (stackActionQuotientForget Tgrp F
              (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left := rfl
      show @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.common b (stackActionQuotientForget Tgrp F
            (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X.toSchPseudofunctor)
          (G := (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor))
        ((a.commonFst b (stackActionQuotientForget Tgrp F
            (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left ≫
          (trivialActionMixedProjection r F hdesc a).left)
        ((a.commonSnd b (stackActionQuotientForget Tgrp F
            (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left ≫
          (trivialActionMixedProjection r F hdesc b).left)
      rw [trivialActionMixedProjection_left r F hdesc a,
        trivialActionMixedProjection_left r F hdesc b, hfst, hsnd]
      exact (Bicategory.associator _ _ _).symm ≪≫
        (Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso _ _) _ ≪≫
          Bicategory.associator _ _ _)
    have hCongr : rationalChowFlatPullback hcommon hF fg₁ hfg₁
          ((a.pair.dimension - r) + b.pair.dimension) hfg₁d v x =
        rationalChowFlatPullback hcommon hF fg₂ hfg₂
          ((a.pair.dimension - r) + b.pair.dimension) hfg₂d' v x := by
      have hFP := flatPullbackCycleMap_congr_twoIso hcommon hF fg₁ fg₂ cell hfg₁ hfg₂
        ((a.pair.dimension - r) + b.pair.dimension) hfg₁d hfg₂d' v
      rw [rationalChowFlatPullback_def, rationalChowFlatPullback_def, hFP]
    have hLHS : (EquivariantDMStack.comparisons
          (⟨F, trivialCoherentAction (yonedaGrp.obj Tgrp) F.val, hF⟩ :
            AffineEquivariantDMStack k r) v).fstPullback a b
          (trivialMixedStageChowPullback r F hF hdesc v a x) =
        rationalChowReindex (show v + (((a.pair.dimension - r) + b.pair.dimension : ℕ) : ℤ) =
            v + (a.pair.dimension : ℤ) - (r : ℤ) + (b.pair.dimension : ℤ) by omega)
          (rationalChowFlatPullback hcommon hF fg₁ hfg₁
            ((a.pair.dimension - r) + b.pair.dimension) hfg₁d v x) := by
      rw [hrepr_a]
      show rationalChowFlatPullback hcommon hXa (a.commonFst b
            (stackActionQuotientForget Tgrp F
              (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)))
          (hcomp.fstFlat a b) b.pair.dimension (hcomp.fstDim a b) _
          (rationalChowReindex _ (rationalChowFlatPullback hXa hF
            (trivialActionMixedProjection r F hdesc a) hflat_a
            (a.pair.dimension - r) hdim_a v x)) = _
      rw [hReindexFP, ← hcomp₁ x, hReindexReindex]
    have hRHS : (EquivariantDMStack.comparisons
          (⟨F, trivialCoherentAction (yonedaGrp.obj Tgrp) F.val, hF⟩ :
            AffineEquivariantDMStack k r) v).sndPullback a b
          (trivialMixedStageChowPullback r F hF hdesc v b x) =
        rationalChowReindex (show v + (((b.pair.dimension - r) + a.pair.dimension : ℕ) : ℤ) =
            v + (a.pair.dimension : ℤ) - (r : ℤ) + (b.pair.dimension : ℤ) by omega)
          (rationalChowFlatPullback hcommon hF fg₂ hfg₂
            ((b.pair.dimension - r) + a.pair.dimension) hfg₂d v x) := by
      rw [hrepr_b]
      show rationalChowReindex (show v + (b.pair.dimension : ℤ) - (r : ℤ) +
              (a.pair.dimension : ℤ) =
            v + (a.pair.dimension : ℤ) - (r : ℤ) + (b.pair.dimension : ℤ) by ring)
          (rationalChowFlatPullback hcommon hXb (a.commonSnd b
              (stackActionQuotientForget Tgrp F
                (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)))
            (hcomp.sndFlat a b) a.pair.dimension (hcomp.sndDim a b) _
            (rationalChowReindex _ (rationalChowFlatPullback hXb hF
              (trivialActionMixedProjection r F hdesc b) hflat_b
              (b.pair.dimension - r) hdim_b v x))) = _
      rw [hReindexFP, ← hcomp₂ x, hReindexReindex, hReindexReindex]
    have hMID : rationalChowReindex (show v + (((a.pair.dimension - r) +
              b.pair.dimension : ℕ) : ℤ) =
            v + (a.pair.dimension : ℤ) - (r : ℤ) + (b.pair.dimension : ℤ) by omega)
          (rationalChowFlatPullback hcommon hF fg₁ hfg₁
            ((a.pair.dimension - r) + b.pair.dimension) hfg₁d v x) =
        rationalChowReindex (show v + (((b.pair.dimension - r) + a.pair.dimension : ℕ) : ℤ) =
            v + (a.pair.dimension : ℤ) - (r : ℤ) + (b.pair.dimension : ℤ) by omega)
          (rationalChowFlatPullback hcommon hF fg₂ hfg₂
            ((b.pair.dimension - r) + a.pair.dimension) hfg₂d v x) := by
      rw [hCongr, ← hFPdim hcommon hF fg₂ hfg₂ hdimEq hfg₂d' hfg₂d v x, hReindexReindex]
    rw [hLHS, hMID, hRHS]
  · -- `b.pair.dimension < r`: the common space is empty.
    have hempty : IsEmpty (GeometricPoint (b.mixed (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X) :=
      (trivialActionMixedStageProjection r F hF hdesc b).2.2.2 (by omega)
    have hNo : ¬ Nonempty (GeometricPoint (a.common b (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X) :=
      fun ⟨pt⟩ => hempty.false ⟨pt.K, pt.point ≫ (a.commonSnd b
        (stackActionQuotientForget Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left⟩
    haveI := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hNo
    haveI := rationalChowGroup_subsingleton_of_isEmpty (a.common b (stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X (v + a.pair.dimension - r + b.pair.dimension)
    exact Subsingleton.elim _ _
  · -- `a.pair.dimension < r`: the common space is empty.
    have hempty : IsEmpty (GeometricPoint (a.mixed (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X) :=
      (trivialActionMixedStageProjection r F hF hdesc a).2.2.2 (by omega)
    have hNo : ¬ Nonempty (GeometricPoint (a.common b (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X) :=
      fun ⟨pt⟩ => hempty.false ⟨pt.K, pt.point ≫ (a.commonFst b
        (stackActionQuotientForget Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left⟩
    haveI := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hNo
    haveI := rationalChowGroup_subsingleton_of_isEmpty (a.common b (stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X (v + a.pair.dimension - r + b.pair.dimension)
    exact Subsingleton.elim _ _
  · -- `a.pair.dimension < r`: the common space is empty.
    have hempty : IsEmpty (GeometricPoint (a.mixed (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X) :=
      (trivialActionMixedStageProjection r F hF hdesc a).2.2.2 (by omega)
    have hNo : ¬ Nonempty (GeometricPoint (a.common b (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X) :=
      fun ⟨pt⟩ => hempty.false ⟨pt.K, pt.point ≫ (a.commonFst b
        (stackActionQuotientForget Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left⟩
    haveI := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hNo
    haveI := rationalChowGroup_subsingleton_of_isEmpty (a.common b (stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X (v + a.pair.dimension - r + b.pair.dimension)
    exact Subsingleton.elim _ _

end HodgeAtoms.Stack
