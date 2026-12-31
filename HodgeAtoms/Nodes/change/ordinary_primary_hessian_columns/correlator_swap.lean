module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.descendant_correlators_swap
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.correlator_swap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_swap
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Bicategory
open AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped TensorProduct DirectSum Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The Koszul sign rule for the fixed-class descendant correlator when two neighbouring
marks `a` and `a + 1` are exchanged, with the classes and the psi powers of the two marks
travelling together. The sign is `-1` exactly when both insertion degrees are odd, as in
`bulkKoszulSign_swap_adjacent`. Subject to the relabelling hypothesis `hpc` (the
marked cotangent line isomorphism under relabelling is not available unconditionally
on main yet). -/
theorem descendantCorrelators_one_adjacent_swap_powers
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (a b : Fin n) (h : b.val = a.val + 1)
    (d : Fin n → ℕ)
    (γ : ∀ i : Fin n, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (d i)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (bs : Fin n → ℕ) :
    letI := Stack.degreeStableMapProperty_isClosed Y n β
    ∀ (hReindexClosed : ∀ (S : LocallyDiscrete (Over (Spec ↧ℂ))ᵒᵖ)
        (η : (Stack.markedMapSlicePseudofunctor Y.structureMap n).obj S),
        (Stack.degreeStableMapProperty Y n β).prop S η →
          (Stack.degreeStableMapProperty Y n β).prop S
            ⟨⟨η.of.obj.reindex (Equiv.swap a b).toEmbedding, η.of.property⟩⟩)
      (rSlice : (Stack.degreeStableMapProperty Y n β).fullsubcategory ⟶
        (Stack.degreeStableMapProperty Y n β).fullsubcategory)
      (hApp : ∀ (S : LocallyDiscrete (Over (Spec ↧ℂ))ᵒᵖ),
        (rSlice.app S).toFunctor =
          Stack.markedMapReindexSliceApp Y.structureMap n (Stack.degreeStableMapProperty Y n β)
            (Equiv.swap a b) hReindexClosed S)
      (r : Stack.StackOver.Hom (Stack.stableMapDMRealization Y n β)
        (Stack.stableMapDMRealization Y n β))
      (hCoh : Stack.IsCoherentSliceComparison
        (Stack.degreeForgetfulMorphism_realization Y n β)
        (Stack.degreeForgetfulMorphism_realization Y n β) rSlice r.left)
      (hM : Stack.IsSeparatedDMFiniteType (Stack.stableMapDMRealization Y n β))
      (hrProper : Stack.IsProperMorphismDMStacks hM hM r)
      (hpc : ∀ k : ℤ, Stack.chowProperPushforward ℂ k hM hM r hrProper
        (descendantPsiCapClass Y n β bs k) =
          descendantPsiCapClass Y n β (bs ∘ Equiv.swap a b) k),
    (descendantCorrelators Y n (bs ∘ Equiv.swap a b)).1 β
        (fun i => DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
          (d ((Equiv.swap a b) i)) (γ ((Equiv.swap a b) i))) =
      (if Odd ((d a : ℤ)) ∧ Odd ((d b : ℤ)) then (-1 : ℚ) else 1) •
        (descendantCorrelators Y n bs).1 β
          (fun i => DirectSum.of
            (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
            (d i) (γ i)) := by
  let _ := Stack.degreeStableMapProperty_isClosed Y n β
  intro hReindexClosed rSlice hApp r hCoh hM hrProper hpc
  classical
  let σ := Equiv.swap a b
  have props := schemePower_projective_integral Y n
  let _ : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := props.1
  let _ : IsLocallyNoetherian (schemePower Y.over n).left := props.2.1
  let _ : IsProjective (schemePower Y.over n).hom := props.2.2.1
  let _ : LocallyOfFiniteType (schemePower Y.over n).hom := props.2.2.2.1
  let _ : IsSeparated (schemePower Y.over n).hom := props.2.2.2.2.1
  let _ : QuasiCompact (schemePower Y.over n).hom := props.2.2.2.2.2
  let _ : (schemePower Y.over n).left.Over (Spec ↧ℂ) := ⟨(schemePower Y.over n).hom⟩
  let _ : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec ↧ℂ) := props.2.2.2.1
  let pTop : TopCat.of (ComplexPoint (schemePower Y.over n)) ⟶ TopCat.of (ComplexPoint (schemePower Y.over n)) :=
    complexAnalytification.map (schemePowerPerm Y.over n σ)
  let f : Fin n → (TopCat.of (ComplexPoint (schemePower Y.over n)) ⟶ TopCat.of (ComplexPoint Y.over)) :=
    Stack.schemePowerProjTop Y.over n
  have hproj : (fun i => pTop ≫ f i) = fun i => f (σ i) := by
    funext i
    exact (complexAnalytification.map_comp _ _).symm.trans
      (congrArg complexAnalytification.map (schemePowerPerm_proj Y.over n σ i))
  have hsum : ∑ i : Fin n, ((bs ∘ σ) i : ℤ) = ∑ i : Fin n, (bs i : ℤ) :=
    Equiv.sum_comp σ (fun i => (bs i : ℤ))
  have hdim : descendantCycleDim Y n (bs ∘ σ) β = descendantCycleDim Y n bs β := by
    rw [descendantCycleDim_eq, descendantCycleDim_eq]
    dsimp only
    rw [hsum]
  by_cases hz : descendantCycleDim Y n bs β < 0
  · rw [descendantCorrelators_one_apply_neg Y n (bs ∘ σ) β _ (hdim.trans_lt hz),
      descendantCorrelators_one_apply_neg Y n bs β _ hz, smul_zero]
  let k := (descendantCycleDim Y n bs β).toNat
  have hk : descendantCycleDim Y n bs β = Int.ofNat k :=
    (Int.toNat_of_nonneg (le_of_not_gt hz)).symm
  have hk' := hdim.trans hk
  have htwice : (bs ∘ σ) ∘ σ = bs := by
    funext i
    exact congrArg bs (Equiv.swap_apply_self a b i)
  have hB : homologyMap ℚ (2 * k) pTop (descendantCycleClass Y n bs β k hk) =
      descendantCycleClass Y n (bs ∘ σ) β k hk' := by
    rw [descendantCycleClass_eq, descendantCycleClass_eq]
    have hpush := homologyMap_projectiveCycleClass_psiEvaluationPushforward_swap Y n β σ
      (bs ∘ σ) hReindexClosed rSlice hApp r hCoh hM hrProper
    rw [htwice] at hpush
    exact hpush hpc k
  let α : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ :=
    fun i => DirectSum.of _ (d i) (γ i)
  let s := if Odd (d a : ℤ) ∧ Odd (d b : ℤ) then (-1 : ℚ) else 1
  have hA : ordinaryCohomologyPullback ℚ pTop.hom (externalCupProduct ℚ n f (α ∘ σ)) =
      s • externalCupProduct ℚ n f α := by
    rw [← externalCupProduct_precomp ℚ pTop n f, hproj]
    have hs : s = (bulkKoszulSign (fun i => (d i : ℤ)) σ : ℚ) := by
      unfold σ s
      rw [bulkKoszulSign_swap_adjacent _ a b h]
      split <;> norm_num
    rw [hs, Int.cast_smul_eq_zsmul]
    exact externalCupProduct_perm_koszul ℚ n f d γ σ
  let L := TopCat.of (ComplexPoint (schemePower Y.over n))
  let component := DirectSum.component ℚ ℕ
    (fun r => ↥(L.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * k)
  let evaluate (z : Homology ℚ L (2 * k)) :
      ↥(L.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * k)) →ₗ[ℚ] ℚ :=
    { toFun := fun x => mixedKroneckerPairing ℚ L (2 * k) x z
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  let pair (z : Homology ℚ L (2 * k)) := (evaluate z).comp component
  have hnat (x : OrdinaryCohomologyRing (ComplexPoint (schemePower Y.over n)) ℚ) :
      pair (descendantCycleClass Y n bs β k hk) (ordinaryCohomologyPullback ℚ pTop.hom x) =
        pair (descendantCycleClass Y n (bs ∘ σ) β k hk') x := by
    have hdeg : (ordinaryCohomologyPullback ℚ pTop.hom x) (2 * k) =
        TopCat.singularCohomologyMap pTop (2 * k) (x (2 * k)) := by
      change ((ordinaryCohomologyPullback ℚ pTop.hom).toLinearMap x) (2 * k) = _
      rw [ordinaryCohomologyPullback_toLinearMap]
      rfl
    change mixedKroneckerPairing ℚ L (2 * k) ((ordinaryCohomologyPullback ℚ pTop.hom x) (2 * k))
      (descendantCycleClass Y n bs β k hk) = _
    rw [hdeg, mixedKroneckerPairing_naturality, hB]
    rfl
  rw [descendantCorrelators_one_apply_ofNat Y n (bs ∘ σ) β _ k hk',
    descendantCorrelators_one_apply_ofNat Y n bs β _ k hk]
  change pair (descendantCycleClass Y n (bs ∘ σ) β k hk') (externalCupProduct ℚ n f (α ∘ σ)) =
    s • pair (descendantCycleClass Y n bs β k hk) (externalCupProduct ℚ n f α)
  rw [← hnat, hA, map_smul]

end HodgeAtoms
