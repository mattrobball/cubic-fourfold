module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.compact_stage_support
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.ordered_support
public import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.def.iritani.rational_bulk_lattice_inclusion
import HodgeAtoms.Nodes.def.iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.api
import HodgeAtoms.Nodes.def.iritani.borel_algebraic_basis
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import Mathlib.Algebra.Module.LinearMap.Rat

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "S" => Spec (CommRingCat.of ℂ)

attribute [local instance high] SubMulAction.mulAction

/-- A compact set of ordinary marked points supports every Laurent coefficient
of a fixed positive-degree bulk term on the fixed locus. -/
theorem geometricBorel_bulk_support
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : (ComplexPoint Y.over)),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)

    {J : Type} [LinearOrder J] (degree : J → ℕ) (bulk : J → (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
    (d : (effectiveNumericalCurveClasses Y.structureMap)) (m : J →₀ ℕ)

    (hd : d ≠ 0) (a : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (na : ℕ) (ha : ∀ q ≠ na, a q = 0) :
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∃ (K : Set (ComplexPoint Y.over)) (v : ℤ → BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      IsCompact K ∧
      (∀ y ∈ K, ∃ (n : ℕ)
        (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
        (F : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 S))) (i : Fin n),
        QuotientAddGroup.mk (markedMapPointImageCycle Y.structureMap F.toStableMap.obj) = d.val ∧
        markedMapMark n i F.toStableMap.obj = y) ∧
      BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ
        (equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk d m
          (borelLoopToRational (ComplexPoint Y.over) (Polynomial.C a))) v ∧
      ∀ (U : Type) [TopologicalSpace U] [MulAction ℂˣ U] [ContinuousSMul ℂˣ U]
        (f : C(U, ComplexPoint Y.over)) (hf : ∀ (t : ℂˣ) (u : U), f (t • u) = t • f u),
        (∀ (t : ℂˣ) (u : U), t • f u = f u) → (∀ u, f u ∉ K) →
        ∀ j, borelCohomologyRingPullback (R := ℂ) f hf (v j) = 0 := by
  classical
  letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨N, basis, deg, ⟨i₀, _⟩, homog⟩ := borelHomogeneousBasis_of_algebraic_action Y action
  cases N with
  | zero => exact Fin.elim0 i₀
  | succ L =>
    obtain ⟨⟨B, cor, hIn⟩, hexp⟩ :=
      (equivariantFundamentalSolutionCoefficientSpec_def Y degree bulk d m _).mp
        (equivariantFundamentalSolutionCoefficient_atInfinity Y action degree bulk hbulk d m)
    let odd := fun j => decide (degree j % 2 = 1)
    let v (j : ℤ) : H := if j ≤ 0 then
      genusZeroFundamentalSolution B bulk odd cor a (decide (na % 2 = 1)) d m (-j).toNat else 0
    let l := m.toMultiset.toList.length + 1
    obtain ⟨K, hK, hthrough, hst⟩ := isCompact_borel_marked_image Y d (l+1) (Fin.last l)
    refine ⟨K, v, hK, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨β, F, hβ, hF⟩ := hthrough y hy
      exact ⟨_, β, F, Fin.last l, hβ, hF⟩
    · rw [borelLoopToRational_apply]
      exact hexp B cor hIn a na ha
    intro U _ _ _ f hf hfix hmiss j
    unfold v
    split
    case isFalse => exact map_zero _
    cases (-j).toNat with
    | zero => rw [genusZeroFundamentalSolution_zero, if_neg (fun h => hd h.1), map_zero]
    | succ k =>
      rw [genusZeroFundamentalSolution_succ, if_neg (fun h => hd h.1)]
      let P := borelCohomologyRingPullback (R := ℂ) f hf
      letI : Module ℚ (BorelCohomologyRing U ℂ) := Module.compHom _ (algebraMap ℚ ℂ)
      let A : Module.Dual (Polynomial ℂ) H →ₗ[ℚ] BorelCohomologyRing U ℂ :=
        (P.toLinearMap.toAddMonoidHom.comp B.symm.toLinearMap.toAddMonoidHom).toRatLinearMap
      have hz : A (descendantBulkCoefficient odd m (fun word => cor d k (a :: word.map bulk))) = 0 := by
        rw [descendantBulkCoefficient_map]
        apply descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero
        intro word hw
        have hlen := (List.mem_permutations.mp (List.mem_toFinset.mp hw)).length_eq
        refine geometricBorel_ordered_support Y L basis deg homog B cor hIn d k
          (a :: word.map bulk) f hf ?_
        intro n i hn hi s
        have he : (a :: word.map bulk).length = l := by simp [l, hlen]
        rw [he] at hn hi
        subst n
        have hi' : i = Fin.last l := Fin.ext hi
        subst i
        obtain ⟨D, hD, hfixed, hmark⟩ := hst s
        refine ⟨D, hD, ?_, hmark⟩
        intro z
        refine TauCeti.BalancedProduct.ind ?_ z
        intro w u
        rw [borelApproximationMap_mk]
        exact fun hm => hmiss u (hfixed w (f u) (fun t => hfix t u) hm)
      have hz' : P (B.symm (descendantBulkCoefficient odd m
          (fun word => cor d k (a :: word.map bulk)))) = 0 := hz
      rcases neg_one_pow_eq_or (R := Polynomial ℂ)
          (if decide (na % 2 = 1) then m.toMultiset.toList.countP odd else 0) with h | h
      · rw [h, one_smul]
        exact hz'
      · rw [h, neg_smul, one_smul, map_neg]
        exact (congrArg Neg.neg hz').trans neg_zero

end HodgeAtoms
