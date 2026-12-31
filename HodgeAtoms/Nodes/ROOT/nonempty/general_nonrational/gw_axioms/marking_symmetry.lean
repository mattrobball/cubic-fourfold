module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Classical DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- For a smooth connected projective complex variety `Y`, integer `n ≥ 0`, curve class
`β ∈ H₂(Y(ℂ), ℤ)`, and permutation `σ ∈ Equiv.Perm (Fin n)`, relabelling the ordered markings of
`M_{0,n}(Y, β)` preserves its virtual fundamental class and permutes its evaluation maps; hence
for homogeneous insertions `γ₁, …, γₙ ∈ H^*(Y(ℂ), ℂ)` the genus-zero primary Gromov–Witten
invariant transforms by the Koszul sign of `σ` for the degrees of the `γᵢ`, and for general
inhomogeneous insertions the identity extends multilinearly via their finite homogeneous
expansions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry"]
theorem marking_symmetry
    (Y : SmoothProjectiveComplexVariety)
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let MSlice := (degreeStableMapProperty Y n β).fullsubcategory
    let M := stableMapDMRealization Y n β
    let ev := evaluationMorphisms Y n β
    let hReindexClosed : ∀ (S : LocallyDiscrete Bᵒᵖ)
        (η : (markedMapSlicePseudofunctor Y.structureMap n).obj S),
        (degreeStableMapProperty Y n β).prop S η →
          (degreeStableMapProperty Y n β).prop S
            ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩ :=
      fun S η hη => degreeStableMapProperty_reindex Y n β (T := S) η σ hη
    (∃ (rSlice : MSlice ⟶ MSlice)
      (hApp : ∀ (S : LocallyDiscrete Bᵒᵖ),
        (rSlice.app S).toFunctor =
          markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β)
            σ hReindexClosed S)
      (r : StackOver.Hom M M),
      IsMarkedMapReindexSliceNat Y.structureMap n (degreeStableMapProperty Y n β)
        σ hReindexClosed rSlice hApp ∧
      (∀ S : B, (rSlice.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      (∀ (S : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op S⟩),
        (r.left.app ⟨op S⟩).toFunctor.obj x = stableMapMarkingRelabeling Y n β σ x) ∧
      IsCoherentSliceComparison
        (degreeForgetfulMorphism_realization Y n β)
        (degreeForgetfulMorphism_realization Y n β) rSlice r.left ∧
      (∀ S : Scheme.{0}, (r.left.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      (∀ i : Fin n,
        liftStrongTrans.{1} rSlice ≫ ev i = ev (σ i)) ∧
      ∃ (hM : IsSeparatedDMFiniteType M)
        (hrProper : IsProperMorphismDMStacks hM hM r),
        ∀ k : ℤ,
          chowProperPushforward ℂ k hM hM r hrProper (virtualFundamentalClass Y n β k) =
            virtualFundamentalClass Y n β k) ∧
    (∀ (d : Fin n → ℕ)
      (γ : ∀ i : Fin n,
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (d i))),
      primaryCorrelator Y n β
        (fun i => DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
          (d (σ i)) (γ (σ i))) =
      (bulkKoszulSign (fun i => (d i : ℤ)) σ : ℂ) *
        primaryCorrelator Y n β
          (fun i => DirectSum.of
            (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
            (d i) (γ i))) ∧
    (∀ (γ : Fin n →
        ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      primaryCorrelator Y n β (fun i => γ (σ i)) =
      ∑ d ∈ Fintype.piFinset (fun i => (γ i).support),
        (bulkKoszulSign (fun i => (d i : ℤ)) σ : ℂ) *
          primaryCorrelator Y n β
            (fun i => DirectSum.of
              (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
              (d i) (γ i (d i)))) := by
  intro B MSlice M ev hReindexClosed
  have hHomogeneous : ∀ (d : Fin n → ℕ)
      (γ : ∀ i : Fin n,
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (d i))),
      primaryCorrelator Y n β
        (fun i => DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
          (d (σ i)) (γ (σ i))) =
      (bulkKoszulSign (fun i => (d i : ℤ)) σ : ℂ) *
        primaryCorrelator Y n β
          (fun i => DirectSum.of
            (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
            (d i) (γ i)) := by
    intro d γ
    obtain ⟨rSlice, hApp, r, _, _, _, hCoh, _, _, hM, hrProper, hVirt⟩ :=
      relabelEquivariance Y n β σ
    exact primaryCorrelator_homogeneous_perm Y n β σ hReindexClosed rSlice hApp r hCoh hM hrProper
      (fun k => by convert hVirt k using 3) d γ
  refine ⟨?_, hHomogeneous, ?_⟩
  · obtain ⟨rSlice, hApp, r, h1, h2, h3, h4, h5, h6, hM, hrProper, h7⟩ :=
      relabelEquivariance Y n β σ
    refine ⟨rSlice, hApp, r, h1, h2, h3, h4, h5, h6, hM, hrProper, fun k => ?_⟩
    have h7k := h7 k
    convert h7k using 3
  · intro γ
    have hExpand : ∀ i : Fin n, γ i = ∑ r ∈ (γ i).support,
        DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) r (γ i r) :=
      fun i => (DirectSum.sum_support_of (γ i)).symm
    have key := MultilinearMap.map_sum_finset (primaryCorrelator Y n β)
      (fun i (r : ℕ) => DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) r (γ (σ i) r))
      (fun i => (γ (σ i)).support)
    refine (congrArg (primaryCorrelator Y n β) (funext fun i => hExpand (σ i))).trans
      (key.trans ?_)
    symm
    refine Finset.sum_nbij' (fun d => d ∘ σ) (fun e => e ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Fintype.mem_piFinset] at hd ⊢
      exact fun i => hd (σ i)
    · intro e he
      rw [Fintype.mem_piFinset] at he ⊢
      intro i
      have hi := he (σ.symm i)
      simpa using hi
    · intro d _
      funext i
      simp
    · intro e _
      funext i
      simp
    · intro d _
      exact (hHomogeneous d (fun i => γ i (d i))).symm

end HodgeAtoms
