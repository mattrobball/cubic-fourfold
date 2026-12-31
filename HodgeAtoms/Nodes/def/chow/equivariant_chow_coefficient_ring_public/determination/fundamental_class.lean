module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point.api
public import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
public import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The equivariant fundamental class of a pure-dimensional nonempty equivariant stack: on
every stable pair its mixed-space representative is the top fundamental class. -/
def equivariantChowFundamentalClass (X : AffineEquivariantDMStack k r) (d : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X)) :
    EquivariantChowGroup X d :=
  ⟨fun a =>
      closedSubstackFundamentalChowClass
        (a.mixed (stackActionQuotientForget Tgrp X.stack X.action))
        ((X.comparisons d).mixedDM a)
        (ClosedSubstack.top _) (d + a.pair.dimension - r),
    by
      rw [equivariantChowGroup_eq_of_nonempty X d hX]
      intro a b
      have htop : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
          (ClosedSubstack.top B).inverseImage f = ClosedSubstack.top A := by
        intro A B f
        apply ClosedSubstack.ext
        apply congrArg Pseudofunctor.ObjectProperty.mk
        funext T x
        apply propext
        change ((ClosedSubstack.top B).inverseImage f).objects.prop T x ↔
          (ClosedSubstack.top A).objects.prop T x
        rw [ClosedSubstack.mem_inverseImage_iff]
        simp [ClosedSubstack.top_objects_prop]
      rw [EdidinGrahamChowComparisons.fstPullback_def,
        EdidinGrahamChowComparisons.sndPullback_def]
      simp only [LinearMap.comp_apply]
      rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass
            ((X.comparisons d).comparisonDM a b) ((X.comparisons d).mixedDM a)
            (a.commonFst b (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons d).fstFlat a b)
            ((X.comparisons d).fstDim a b)
            (ClosedSubstack.top (a.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X),
        rationalChowFlatPullback_closedSubstackFundamentalChowClass
            ((X.comparisons d).comparisonDM a b) ((X.comparisons d).mixedDM b)
            (a.commonSnd b (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons d).sndFlat a b)
            ((X.comparisons d).sndDim a b)
            (ClosedSubstack.top (b.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X)]
      have htopA :
          (ClosedSubstack.top (a.mixed
            (stackActionQuotientForget Tgrp X.stack X.action)).X).inverseImage
              (a.commonFst b (stackActionQuotientForget Tgrp X.stack X.action)).left =
            ClosedSubstack.top (a.common b
              (stackActionQuotientForget Tgrp X.stack X.action)).X := by
        have h := htop (a.commonFst b (stackActionQuotientForget Tgrp X.stack X.action)).left
        exact h
      have htopB :
          (ClosedSubstack.top (b.mixed
            (stackActionQuotientForget Tgrp X.stack X.action)).X).inverseImage
              (a.commonSnd b (stackActionQuotientForget Tgrp X.stack X.action)).left =
            ClosedSubstack.top (a.common b
              (stackActionQuotientForget Tgrp X.stack X.action)).X := by
        have h := htop (a.commonSnd b (stackActionQuotientForget Tgrp X.stack X.action)).left
        exact h
      have hL :
          closedSubstackFundamentalChowClass
            (a.common b (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons d).comparisonDM a b)
            ((ClosedSubstack.top (a.mixed
              (stackActionQuotientForget Tgrp X.stack X.action)).X).inverseImage
                (a.commonFst b (stackActionQuotientForget Tgrp X.stack X.action)).left)
            (d + a.pair.dimension - r + b.pair.dimension) =
          closedSubstackFundamentalChowClass
            (a.common b (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons d).comparisonDM a b)
            (ClosedSubstack.top (a.common b
              (stackActionQuotientForget Tgrp X.stack X.action)).X)
            (d + a.pair.dimension - r + b.pair.dimension) :=
        congrArg (fun W => closedSubstackFundamentalChowClass
          (a.common b (stackActionQuotientForget Tgrp X.stack X.action))
          ((X.comparisons d).comparisonDM a b) W
          (d + a.pair.dimension - r + b.pair.dimension)) htopA
      have hR :
          closedSubstackFundamentalChowClass
            (a.common b (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons d).comparisonDM a b)
            ((ClosedSubstack.top (b.mixed
              (stackActionQuotientForget Tgrp X.stack X.action)).X).inverseImage
                (a.commonSnd b (stackActionQuotientForget Tgrp X.stack X.action)).left)
            (d + b.pair.dimension - r + a.pair.dimension) =
          closedSubstackFundamentalChowClass
            (a.common b (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons d).comparisonDM a b)
            (ClosedSubstack.top (a.common b
              (stackActionQuotientForget Tgrp X.stack X.action)).X)
            (d + b.pair.dimension - r + a.pair.dimension) :=
        congrArg (fun W => closedSubstackFundamentalChowClass
          (a.common b (stackActionQuotientForget Tgrp X.stack X.action))
          ((X.comparisons d).comparisonDM a b) W
          (d + b.pair.dimension - r + a.pair.dimension)) htopB
      rw [hL, hR]
      rw [closedSubstackFundamentalChowClass_reindex
        ((X.comparisons d).comparisonDM a b) (ClosedSubstack.top _)]⟩

/-- Evaluation of the equivariant fundamental class at a stable pair is the top fundamental
class on its mixed space. -/
theorem equivariantChowFundamentalClass_eval (X : AffineEquivariantDMStack k r) (d : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r d X.toStackOver.chowDimension) :
    equivariantChowEval X d hX a (equivariantChowFundamentalClass X d hX) =
      closedSubstackFundamentalChowClass
        (a.mixed (stackActionQuotientForget _ X.stack X.action))
        ((X.comparisons d).mixedDM a)
        (ClosedSubstack.top _) (d + a.pair.dimension - r) := by
  rw [equivariantChowEval_apply]
  rfl

/-- The equivariant point has a geometric point. -/
theorem equivariantChowPoint_nonempty (k : Type u) [Field k] (r : ℕ) :
    Nonempty (GeometricPoint (equivariantChowPoint (k := k) r).toStackOver.X) := by
  let Sk := Spec (CommRingCat.of k)
  let Pnt : Over Sk := Over.mk (𝟙 Sk)
  let P := equivariantChowPoint (k := k) r
  have hPval : P.stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Pnt) :=
    (Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).1
  obtain ⟨e, _⟩ := ofSlice_ofPresheaf_equiv_schemeStack Pnt
    P.stack.property.1 P.stack.property.2 hPval
  have hS : Nonempty (GeometricPoint (schemeStack Sk)) := by
    let Ω := AlgebraicClosure k
    let pt : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of Ω)))
        (schemeStack Sk) :=
      HodgeAtoms.schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    exact ⟨⟨Ω, pt⟩⟩
  exact nonempty_geometricPoint_of_hom e.left hS

/-- The equivariant fundamental class of the equivariant point. -/
def equivariantChowPointFundamentalClass :
    EquivariantChowGroup (equivariantChowPoint (k := k) r) 0 :=
  equivariantChowFundamentalClass (equivariantChowPoint (k := k) r) 0
    (equivariantChowPoint_nonempty k r)

end HodgeAtoms.Stack
