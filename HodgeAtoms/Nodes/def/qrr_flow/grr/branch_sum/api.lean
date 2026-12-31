module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
import HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack QRR
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- A glued degree absent from the numerical fibre has no stable maps:
all line-bundle pairings of any such map would be the sum of the two branch pairings. -/
theorem qrrFlowGRRNoPoints (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d₁ d₂ : effectiveNumericalCurveClasses Y.structureMap) (δ γ : H₂(Y))
    (hδ : δ ∈ representedStableMapHomologyClasses Y.over d₁)
    (hγ : γ ∈ representedStableMapHomologyClasses Y.over d₂)
    (h : δ + γ ∉ representedStableMapHomologyClasses Y.over (d₁ + d₂)) :
    IsEmpty (StackPoints (stableMapDMRealization Y n (δ+γ)).X) := by
  classical
  apply stableMap_points_empty_of_no_complex_family
  let β := δ + γ
  let point := Over.mk (𝟙 (Spec (.of ℂ)))
  let : LocallyOfFiniteType point.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  let : QuasiCompact point.hom :=
    inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
  refine ⟨fun x => h ?_⟩
  have hComparison :=
    (Stack.arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.1 point β
  have hDegree : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n point x.obj β = ⊤ :=
    Eq.mp (congrFun hComparison x.obj) x.property.1
  have hLocus := congrArg (fun U : point.left.Opens => (U : Set point.left)) hDegree
  let family : (Stack.stableMapSlicePseudofunctor Y.structureMap n).obj ⟨op point⟩ :=
    ⟨x.obj, x.property.2⟩
  let f : Stack.GenusZeroStableMap Y.over n β point := ⟨family, hLocus⟩
  refine ⟨n, f, ?_⟩
  obtain ⟨_, f₁, hf₁⟩ := hδ
  obtain ⟨_, f₂, hf₂⟩ := hγ
  change _ = d₁.val + d₂.val
  rw [← hf₁, ← hf₂, ← QuotientAddGroup.mk_add]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply AddSubgroup.mem_iInf.mpr
  intro L
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let : IsProjective Y.over.hom := inferInstanceAs (IsProjective Y.structureMap)
  let : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
  let : SecondCountableTopology (ComplexPoint Y.over) :=
    generalAnalyticLineBundle_finite_type_second_countable Y.over
  rw [AddMonoidHom.mem_ker, map_sub, map_add,
    stableMapPointImageCycle_pairing Y.over hd.choose L f,
    stableMapPointImageCycle_pairing Y.over hd.choose L f₁,
    stableMapPointImageCycle_pairing Y.over hd.choose L f₂]
  dsimp only [β]
  rw [map_add, map_add, sub_self]

variable (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)

/-- An unstable branch has no virtual contribution in any bidegree. -/
theorem qrrFlowGRRBranchUnstable (n : ℕ) (δ : H₂(F)) (h : ¬ (δ ≠ 0 ∨ 3 ≤ n))
    (k : Fin n → ℕ) (a : Fin n → CohomologyRing F) (i j : ℕ) :
    qrrFlowGRRBranchValue F hW V n δ k a i j = 0 := by
  have hδ : δ = 0 := Classical.byContradiction fun hn => h (.inl hn)
  have hn : ¬ 3 ≤ n := fun ht => h (.inr ht)
  subst δ
  have hPoints : IsEmpty (Stack.StackPoints (Stack.stableMapDMRealization F n 0).X) :=
    stableMap_points_empty_of_no_complex_family F n 0
      (degreeZero_unstable_no_complex_family F n (by omega))
  have hVirtual : ∀ m : ℤ, virtualFundamentalClass F n 0 m = 0 := fun m => by
    have := rationalChowGroup_subsingleton_of_isEmpty (Stack.stableMapDMRealization F n 0).X m
    exact Subsingleton.elim _ _
  unfold qrrFlowGRRBranchValue
  rw [qrrFlowVirtualClass_lof, hVirtual, map_zero, map_zero]

variable {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (n : ℕ) (w : Fin n → I) (k : Fin n → ℕ) (o : I) (q : ℕ)
    (α : W) (r s l m c : ℕ) (S : Finset (Fin n))

/-- Either unstable side kills the ordered contraction before summing classes. -/
theorem qrrFlowGRRBoundaryUnstable (δ γ : H₂(F))
    (h : ¬ ((δ ≠ 0 ∨ 3 ≤ S.card+1) ∧ (γ ≠ 0 ∨ 3 ≤ Sᶜ.card+2))) :
    qrrFlowGRRBoundaryValue F hW V φ deg n w k o q α r s l m c S δ γ = 0 := by
  by_cases hδ : δ ≠ 0 ∨ 3 ≤ S.card+1
  · have hγ := fun hg => h ⟨hδ, hg⟩
    simp only [qrrFlowGRRBoundaryValue, qrrFlowGRRBranchUnstable F hW V _ γ hγ,
      mul_zero, Finset.sum_const_zero, ite_self, smul_zero]
  · simp only [qrrFlowGRRBoundaryValue, qrrFlowGRRBranchUnstable F hW V _ δ hδ,
      zero_mul, mul_zero, Finset.sum_const_zero, ite_self, smul_zero]

theorem qrrFlowGRRBoundaryValue_eq (δ δ₂ : H₂(F)) :
    qrrFlowGRRBoundaryValue F hW V φ deg n w k o q α r s l m c S δ δ₂ =
  let D := TopologicalSpace.dim F.over.left
  (-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) S Sᶜ •
  ∑ e : I, (-1 : ℤ) ^ deg e •
    let A := qrrFlowGRRBranchValue F hW V (S.card + 1) δ
      (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m)
      (Fin.snoc (α := fun _ => CohomologyRing F)
        (fun i => φ (w (S.orderEmbOfFin rfl i))) (φ e))
    ∑ u ∈ Finset.range (D + 1), ∑ v ∈ Finset.range (D + 1),
      let B := qrrFlowGRRBranchValue F hW V (Sᶜ.card + 2) δ₂
        (Fin.cons (α := fun _ => ℕ) c (Fin.snoc (α := fun _ => ℕ)
          (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q))
        (Fin.cons (α := fun _ => CohomologyRing F)
          (bundleChernCharacter F (V α) l *
            (((twistExponent F V) ^ u).coeff v * dualVectors F φ e))
          (Fin.snoc (α := fun _ => CohomologyRing F)
            (fun i => φ (w (Sᶜ.orderEmbOfFin rfl i))) (φ o)))
      if u ≤ r ∧ v ≤ s then
        ((-1 : ℂ) ^ u * (u.factorial : ℂ)⁻¹) *
          ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1),
            A i h * B (r-u-i) (s-v-h)
      else 0 := by unfold qrrFlowGRRBoundaryValue; rfl


/-- A branch coefficient pairs the twist of its descendant cycle. -/
theorem qrrFlowGRRBranchValue_eq (δ : H₂(F)) (a : Fin n → CohomologyRing F)
    (i h : ℕ) :
    qrrFlowGRRBranchValue F hW V n δ k a i h =
      qrrFlowEvaluationPairing F n δ a (gwVirtualDimension F n δ - (∑ t, k t : ℕ) - h)
        (((qrrFlowTwistingOperationTotal n δ W hW V h).coeff i).val
          (((List.finRange n).map fun t => stableMapPsiPowerTotal F n δ t (k t)).prod
            (virtualFundamentalClass F n δ).classes)) := by
  rw [qrrFlowGRRBranchValue, qrrFlowVirtualPairing_eval, Nat.cast_sum]

end HodgeAtoms
