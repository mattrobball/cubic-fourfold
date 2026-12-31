module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pushforward_eq_of_obj_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.degree_invariant
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.PUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Category.ReflQuiv
import Mathlib.CategoryTheory.Galois.FullSubcategory
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.Nat.Upto
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.GroupAction.Embedding
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Category.LightProfinite.Basic
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StarOrdered
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.List
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.ScottTopology
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UniformSpace.Closeds

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

/-- Proper pushforward by the stack endomorphism induced by marking relabeling fixes every
degree of the stable-map virtual fundamental class. -/
@[blueprint "relabel_equivariance_virtual_class"]
theorem relabelEquivarianceVirtualClass
    (Y : SmoothProjectiveComplexVariety)
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    let M := stableMapDMRealization Y n β
    ∀ (r : StackOver.Hom M M)
      (hRelabel : ∀ (S : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op S⟩),
        (r.left.app ⟨op S⟩).toFunctor.obj x = stableMapMarkingRelabeling Y n β σ x)
      (hM : IsSeparatedDMFiniteType M)
      (hrProper : IsProperMorphismDMStacks hM hM r),
      ∀ k : ℤ,
        chowProperPushforward ℂ k hM hM r hrProper (virtualFundamentalClass Y n β k) =
          virtualFundamentalClass Y n β k := by
  intro M r hRelabel hM hrProper k
  let r₀ : StackOver.Hom M M := stableMapRelabelingMorphism Y n β σ
  have hr₀Obj : ∀ (S : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op S⟩),
      (r₀.left.app ⟨op S⟩).toFunctor.obj x = stableMapMarkingRelabeling Y n β σ x :=
    fun S x => stableMapRelabelingMorphism_obj Y n β σ S x
  have hr₀Equiv : ∀ S : Scheme.{0}, (r₀.left.app ⟨op S⟩).toFunctor.IsEquivalence :=
    stableMapRelabelingMorphism_isEquivalence Y n β σ
  let r₀Inv : StackOver.Hom M M := stableMapRelabelingMorphism Y n β σ.symm
  have hr₀InvObj : ∀ (S : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op S⟩),
      (r₀Inv.left.app ⟨op S⟩).toFunctor.obj x =
        stableMapMarkingRelabeling Y n β σ.symm x :=
    fun S x => stableMapRelabelingMorphism_obj Y n β σ.symm S x
  have hMProper := (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
  have hr₀Proper : IsProperMorphismDMStacks hM hM r₀ :=
    properDMStack_hom_isProper hM hM hMProper r₀
  have hr₀InvProper : IsProperMorphismDMStacks hM hM r₀Inv :=
    properDMStack_hom_isProper hM hM hMProper r₀Inv
  have hEqPush : chowProperPushforward ℂ k hM hM r hrProper =
      chowProperPushforward ℂ k hM hM r₀ hr₀Proper :=
    chowProperPushforward_eq_of_obj_eq k hM hM r r₀ hrProper hr₀Proper
      (fun S x => (hRelabel S x).trans (hr₀Obj S x).symm)
  rw [hEqPush]
  have hReindexInv : ∀ (S : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op S⟩),
      stableMapMarkingRelabeling Y n β σ (stableMapMarkingRelabeling Y n β σ.symm x) = x := by
    intro S x
    rcases x with ⟨⟨base, ⟨⟨⟨⟨curve, map, w⟩, hF⟩⟩, hprop⟩⟩, y2⟩
    cases curve
    dsimp only [stableMapMarkingRelabeling, TauCeti.AlgebraicGeometry.PrestableMap.reindex,
      TauCeti.AlgebraicGeometry.PointedPrestableFamily.reindex]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    funext i
    simp
  have hCompObj : ∀ (S : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op S⟩),
      ((show M.toOver ⟶ M.toOver from r₀Inv ≫ r₀).left.app ⟨op S⟩).toFunctor.obj x =
        ((𝟙 (StackOver.toOver M) : StackOver.Hom M M).left.app ⟨op S⟩).toFunctor.obj x := by
    intro S x
    change (r₀.left.app ⟨op S⟩).toFunctor.obj ((r₀Inv.left.app ⟨op S⟩).toFunctor.obj x) = x
    exact (hr₀Obj S _).trans ((congrArg (stableMapMarkingRelabeling Y n β σ) (hr₀InvObj S x)).trans
      (hReindexInv S x))
  have hPushRightInv : ∀ α : rationalChowGroup M.X k,
      chowProperPushforward ℂ k hM hM r₀ hr₀Proper
        (chowProperPushforward ℂ k hM hM r₀Inv hr₀InvProper α) = α := by
    intro α
    have hcomp := (chowProperPushforward_comp ℂ k hM hM hM r₀Inv r₀ hr₀InvProper hr₀Proper).2
    have hid := (chowProperPushforward_id ℂ k hM).2
    have hcompId := chowProperPushforward_eq_of_obj_eq k hM hM
      (show M.toOver ⟶ M.toOver from r₀Inv ≫ r₀) (𝟙 (StackOver.toOver M))
      (dmStackProperComposition hM hM hM r₀Inv r₀ hr₀InvProper hr₀Proper)
      (dmStackProperIdentity M hM) hCompObj
    have hfun := LinearMap.congr_fun (hcomp.symm.trans (hcompId.trans hid)) α
    simpa [LinearMap.comp_apply] using hfun
  obtain ⟨hrFlat, hrPure, hSq⟩ := relabelIntrinsicConeSquare Y n β σ
  have unpack : ∀ (P : ∀ B C : TauCeti.AlgebraicGeometry.StackInGroupoids.{0},
      TauCeti.AlgebraicGeometry.StackInGroupoids.Hom M.X B →
        TauCeti.AlgebraicGeometry.StackInGroupoids.Hom C B → Prop),
      stableMapUniversalSquareWith Y n β (some (fun {B C} p q => P B C p q)) →
        ∃ (B C : TauCeti.AlgebraicGeometry.StackInGroupoids.{0})
          (p : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom M.X B)
          (q : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom C B), P B C p q := by
    intro P h
    rw [stableMapUniversalSquareWith_eq] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hP⟩ := h
    exact ⟨_, _, _, _, hP⟩
  obtain ⟨B, C, p, q, hData⟩ := unpack _ hSq
  rcases hData with ⟨potData, iB, e, hiBFlat, -, -,
    ι, hFin, partition, hPiece, hProper, hPiece', hProper', hFlatPiece, hPurePiece,
    r₁, r₀', pot_i, pot'_i, e_i, w_i, w'_i, hPieces, hVfc, hVfc'⟩
  let _ : Fintype ι := hFin
  have hReindexPush : ∀ {A D : StackOver (Spec (CommRingCat.of ℂ))}
      (hA : IsDeligneMumford A.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack A ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack A)
      (hD : IsDeligneMumford D.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack D ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack D)
      (f : StackOver.Hom A D) (hf : IsProperMorphismDMStacks hA hD f)
      {j₁ j₂ : ℤ} (hj : j₁ = j₂) (x : rationalChowGroup A.X j₁),
      rationalChowReindex (X := D.X) hj (chowProperPushforward ℂ j₁ hA hD f hf x) =
        chowProperPushforward ℂ j₂ hA hD f hf (rationalChowReindex (X := A.X) hj x) := by
    intro A D hA hD f hf j₁ j₂ hj x
    subst hj
    rfl
  have hReindexZero : ∀ {A : TauCeti.AlgebraicGeometry.StackInGroupoids.{0}}
      {j₁ j₂ : ℤ} (hj : j₁ = j₂),
      rationalChowReindex (X := A) hj (0 : rationalChowGroup A j₁) = 0 := by
    intro A j₁ j₂ hj
    subst hj
    rfl
  have hPull :
      rationalChowReindex (X := M.X) (Int.add_zero k)
        (rationalChowFlatPullback hM hM r₀ hrFlat 0 hrPure k
          (virtualFundamentalClass Y n β k)) =
        virtualFundamentalClass Y n β k := by
    conv_lhs => rw [hVfc k]
    conv_rhs => rw [hVfc' k]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hBase := flatProperBaseChange (K := ℂ) (hPiece idx) hM hM
      ((partition.piece idx).inclusionOver M) (hProper idx) r₀ hrFlat 0 hrPure
      (hFlatPiece idx) (hPurePiece idx) k
    rcases hBase with ⟨hX', hp', hBC⟩
    have hApply := LinearMap.congr_fun hBC
      (if hk : ((n : ℤ) - 3) + (r₀' idx : ℤ) - (r₁ idx : ℤ) = k then
        rationalChowReindex hk
          (behrendFantechiVirtualClass (hPiece idx) potData.hB_dim _ (pot_i idx) (w_i idx))
      else 0)
    simp only [LinearMap.comp_apply] at hApply
    rw [hApply]
    refine (hReindexPush hX' hM _ hp' (Int.add_zero k) _).trans ?_
    congr 1
    by_cases hk : ((n : ℤ) - 3) + (r₀' idx : ℤ) - (r₁ idx : ℤ) = k
    · simp only [hk, ↓reduceDIte]
      obtain ⟨hSquare, hCompatible⟩ := hPieces idx
      obtain ⟨square, apex, first, second, comm⟩ := hSquare.exists_square
      have hFB := behrendFantechiVirtualClass_flatBaseChange
        (hPiece idx) (hPiece' idx) potData.hB_dim potData.hB_dim
        _ _ (StackOver.twoFibreProductFst ((partition.piece idx).inclusionOver M) r₀) iB
        (e_i idx) square apex first second comm
        hiBFlat (hFlatPiece idx) (hPurePiece idx) (by omega)
        (pot_i idx) (pot'_i idx) hCompatible (w_i idx) (w'_i idx)
      subst hk
      simpa [rationalChowReindex] using hFB
    · simp only [hk, ↓reduceDIte, map_zero, hReindexZero]
  let f := chowProperPushforward ℂ k hM hM r₀ hr₀Proper
  let g := chowProperPushforward ℂ k hM hM r₀Inv hr₀InvProper
  let pull : rationalChowGroup M.X k → rationalChowGroup M.X k := fun α =>
    rationalChowReindex (X := M.X) (Int.add_zero k)
      (rationalChowFlatPullback hM hM r₀ hrFlat 0 hrPure k α)
  have hpf : ∀ α, pull (f α) = α := fun α =>
    rationalChowFlatPullback_comp_pushforward_of_isEquivalence hM hM r₀ hr₀Equiv hr₀Proper
      hrFlat hrPure k α
  have hfp : ∀ α, f (pull α) = α := fun α => by
    have h1 : pull (f (g α)) = g α := hpf (g α)
    rw [hPushRightInv α] at h1
    rw [h1, hPushRightInv α]
  calc f (virtualFundamentalClass Y n β k)
      = f (pull (virtualFundamentalClass Y n β k)) := congrArg f hPull.symm
    _ = virtualFundamentalClass Y n β k := hfp (virtualFundamentalClass Y n β k)

end HodgeAtoms.Stack
