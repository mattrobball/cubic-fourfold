module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_word_of_lines
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.commuting_word_algebra
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_singleton.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.comp.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The finite-stage homogeneous recurrence for last-mark descendant coefficients follows from
generic trivialization on integral closed subtests of mixed cotangent and character lines
`P^m ⊗ χ^{-a}` over each represented homology class. -/
theorem stageDescendantCoefficient_homogeneousRecurrence_of_generic_lines
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (n : ℕ) (hn : 0 < n) (d : effectiveNumericalCurveClasses Y.structureMap)
    (hgen :
      let hT : IsSplitTorusOver T :=
        ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
      ∀ (c : representedStableMapNumericalFiber Y d),
        let X₀ := stableMapEquivariantChowStack Y T hT n c.val.2 (𝟙 T)
        let Q := (stackActionQuotient T X₀.stack X₀.action).X
        let q := stackActionQuotientForget T X₀.stack X₀.action
        letI : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
          dmFiniteTypeProperStacks.pointsTopology Q
        ∀ (P : StackFiniteLocallyFreeModule Q),
          IsStableMapQuotientMarkedLine Y T hT n c.val.2 (𝟙 T)
            ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ P →
          let L : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Q := fun r =>
            stackFiniteLocallyFree_tensor (stackLineNatPow P r.1.1)
              (stackFiniteLocallyFree_pullback q.left
                (torusCharacterLine split (Finsupp.single ⟨0⟩ (-r.2))))
          ∀ C : Set (dmFiniteTypeProperStacks.points Q), IsClosed C → IsIrreducible C →
            ∃ (Z : Set (dmFiniteTypeProperStacks.points Q)) (r : {m : ℕ // 0 < m} × ℤ),
              IsClosed Z ∧ Z ⊂ C ∧
              ∀ (X : StackOver S) (g : StackInGroupoids.Hom X.X Q),
                Set.range (stackPointsMap g) ⊆ C \ Z →
                ∀ W : IntegralSubstack.IntegralClosedSubstack X,
                  Nonempty ((stackFiniteLocallyFree_pullback (W.W.inclusionOver X).left
                    (stackFiniteLocallyFree_pullback g (L r))).carrier ≅
                    (stackFiniteLocallyFree_unit (W.W.toStackOver X).X).carrier)) :
    ∃ (D e : ℕ) (c : ℕ → ℂ), c D ≠ 0 ∧
      ∀ (s : ℕ) (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
          n s (2 * s) (borelApproximation (ComplexPoint Y.over) s)
          (borelApproximation PUnit s)),
        (∀ c : representedStableMapNumericalFiber Y d,
          IsGeometricStableMapBorelStage Y n c.val.2 s
            (stage.reindex (fun _ : PUnit.{1} => c))) →
        ∀ (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : ℕ),
          ∑ j ∈ Finset.range (D + 1), c j •
            ((borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ)) ^ (e + (D - j)) *
              cohomologyInvTotal (finiteBorelDescendantCoefficient d
                (representedStableMapNumericalFiber Y d) Prod.fst
                (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
                (mem_representedStableMapNumericalFiber Y d) stage
                (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j))
                (fun i => if i.val + 1 = n then k + j else 0))) = 0 := by
  have hword_each := fun (c : representedStableMapNumericalFiber Y d) =>
    exists_stage_chern_word_of_generic_lines Y n hn c.val.2 (hgen c)
  choose wOf hwOf using hword_each
  let W : List ({m : ℕ // 0 < m} × ℤ) :=
    ((Finset.univ : Finset (representedStableMapNumericalFiber Y d)).toList.map wOf).flatten
  obtain ⟨coef, hTop, _, hExp⟩ := exists_commuting_word_expansion W
  refine ⟨W.length, 0, fun j => (coef j : ℂ), Rat.cast_ne_zero.mpr hTop, ?_⟩
  intro s stage mark v k
  simp only [Nat.zero_add]
  have hsplit : ∀ j : ℕ,
      cohomologyInvTotal (finiteBorelDescendantCoefficient d
        (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) stage
        (fun i => borelStageRestriction (ComplexPoint Y.over) s (v i))
        (fun i => if i.val + 1 = n then k + j else 0)) =
      ∑ c : representedStableMapNumericalFiber Y d,
        cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
          (fun _ => d) (fun _ => True) (by intro z; simp)
          (stage.reindex (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => c))
          (fun i => borelStageRestriction (ComplexPoint Y.over) s (v i))
          (fun i => if i.val + 1 = n then k + j else 0)) := by
    intro j
    rw [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex d
      (representedStableMapNumericalFiber Y d), map_sum]
  simp_rw [hsplit, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hcMem : wOf c ∈
      (Finset.univ : Finset (representedStableMapNumericalFiber Y d)).toList.map wOf :=
    List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩
  obtain ⟨L₁, L₂, hW⟩ := List.mem_iff_append.mp hcMem
  have hW_flat : W = L₁.flatten ++ wOf c ++ L₂.flatten := by
    dsimp only [W]
    rw [hW]
    simp [List.flatten_append, List.append_assoc]
  have hre : (stage.reindex (fun _ : PUnit.{1} => c)).reindex
      (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => PUnit.unit) =
      stage.reindex (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => c) :=
    FiniteBorelDescendantStage.reindex_reindex stage (fun _ : PUnit.{1} => c)
      (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => PUnit.unit)
  rw [← hre]
  refine IsGeometricStableMapBorelStage.singleton_relation_of_word Y n hn d c.val.2 s
    (stage.reindex (fun _ : PUnit.{1} => c)) (mark c) W coef hExp ?_ v k
  intro hT' split' X₀ Q q P hPL L cap X hX g x
  rw [hW_flat, List.foldr_append, List.foldr_append]
  have hzero_mid : (wOf c).foldr (cap X hX g) (L₂.flatten.foldr (cap X hX g) x) =
      ⟨((wOf c).foldr (cap X hX g) (L₂.flatten.foldr (cap X hX g) x)).1, 0⟩ :=
    Sigma.ext rfl (heq_of_eq (hwOf c P hPL X hX g _))
  have hzero_pres : ∀ (u : List ({m : ℕ // 0 < m} × ℤ)) (t : ℤ),
      (u.foldr (cap X hX g) ⟨t, 0⟩).2 = 0 := by
    intro u
    induction u with
    | nil => intro t; rfl
    | cons r rest ih =>
      intro t
      rw [List.foldr_cons]
      have hrest : rest.foldr (cap X hX g) ⟨t, 0⟩ = ⟨(rest.foldr (cap X hX g) ⟨t, 0⟩).1, 0⟩ :=
        Sigma.ext rfl (heq_of_eq (ih t))
      rw [hrest]
      exact map_zero _
  rw [hzero_mid]
  exact hzero_pres L₁.flatten _

end HodgeAtoms
