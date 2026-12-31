module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api

import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.linear.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.insertion_stage_perm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.adjacent_extension

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T₁).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  (actionY : IsRankOneTorusAction Y)

local notation "H₁[" Y "]" => BorelCohomologyRing (ComplexPoint (Y).over) ℂ

/-- Exchanging two neighbouring homogeneous insertions multiplies a primary equivariant invariant by
the sign of the exchange. -/
theorem isGeometricBorelDescendantValue_swap (d : effectiveNumericalCurveClasses Y.structureMap)
    (l r : List H₁[Y]) (x y : H₁[Y]) (nx ny : ℕ) (hx : ∀ q, q ≠ nx → x q = 0)
    (hy : ∀ q, q ≠ ny → y q = 0) (p : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue Y (l ++ y :: x :: r).length d (l ++ y :: x :: r).get
      (fun _ => 0) p) :
    IsGeometricBorelDescendantValue Y (l ++ x :: y :: r).length d (l ++ x :: y :: r).get
      (fun _ => 0) ((-1) ^ (nx * ny) * p) := by
  let L := l ++ y :: x :: r
  let L' := l ++ x :: y :: r
  let i : Fin L.length := ⟨l.length, by simp [L]⟩
  let j : Fin L.length := ⟨l.length + 1, by simp [L]⟩
  have e : L'.length = L.length := by simp [L, L']
  have he : (fun t => L'.get (Fin.cast e.symm t)) =
      fun t => L.get (Equiv.swap i j t) := by
    funext t
    by_cases h : t = i
    · subst t
      simp [L, L', List.get_eq_getElem, i, j, List.getElem_append_right]
    by_cases h' : t = j
    · subst t
      simp [L, L', List.get_eq_getElem, i, j, List.getElem_append_right]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    simp only [List.get_eq_getElem, Fin.val_cast, L, L']
    by_cases ht : t.val < l.length
    · rw [List.getElem_append_left ht, List.getElem_append_left ht]
    have hn : l.length ≤ t.val := by omega
    rw [List.getElem_append_right hn, List.getElem_append_right hn]
    have tail : ∀ k : ℕ, 2 ≤ k → ∀ (h₁ : k < (x :: y :: r).length)
        (h₂ : k < (y :: x :: r).length), (x :: y :: r)[k]'h₁ = (y :: x :: r)[k]'h₂ := by
      rintro (_ | (_ | k)) hk h₁ h₂
      · omega
      · omega
      · rfl
    apply tail
    have h₁ : t.val ≠ l.length := fun a => h (Fin.ext a)
    have h₂ : t.val ≠ l.length + 1 := fun a => h' (Fin.ext a)
    omega
  have transfer (n m : ℕ) (h : n = m) (u : Fin n → H₁[Y]) (p : Polynomial ℂ) :
      IsGeometricBorelDescendantValue Y m d (fun t => u (Fin.cast h.symm t)) (fun _ => 0) p →
        IsGeometricBorelDescendantValue Y n d u (fun _ => 0) p := by
    subst m
    exact id
  apply transfer _ _ e L'.get
  rw [he, ← map_one (Polynomial.C : ℂ →+* Polynomial ℂ), ← map_neg, ← map_pow]
  refine geometricBorelDescendantValue_of_stage_scale Y L.length d L.get _
    (fun _ => 0) _ (by simp) p hp ?_
  intro stages mark s
  let Z := ComplexPoint Y.over
  let v := fun t => borelStageRestriction Z s (L.get t)
  let k : Fin L.length → ℕ := fun _ => 0
  let F := fun inputs => finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d)
    Prod.fst (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
    (mem_representedStableMapNumericalFiber Y d) (stages s) inputs k
  have component (z : H₁[Y]) (a : ℕ) (h : ∀ q, q ≠ a → z q = 0) :
      z = DirectSum.of (borelRingFamily Z) a (z a) := by
    apply DirectSum.ext
    intro q
    by_cases e : q = a
    · subst q
      simp
    · rw [h q e]
      exact (DirectSum.of_eq_of_ne (β := borelRingFamily Z) a q (z a) e).symm
  simp only [atStage_eq_atStageMap, atStageMap_eq_borelStageRestriction]
  refine borelAdjacent_linear_extension (borelStageFamily Z s) F i j (by simp [i,j])
    ny nx ((-1 : ℂ) ^ (nx * ny)) ?_ ?_ v ?_ ?_
  · intro inputs t u w
    exact finiteBorelDescendantCoefficient_slot_add d _ Prod.fst _
      (mem_representedStableMapNumericalFiber Y d) (stages s) inputs t u w k
  · intro deg u hi hj
    have hs := stage_perm_adjacent Y L.length d i j rfl stages mark s
    let c := fun x => Classical.choose (hs x)
    have hc := fun x => Classical.choose_spec (hs x)
    have hcoef := finiteBorelDescendantCoefficient_perm_of_self_map
      d (representedStableMapNumericalFiber Y d) Prod.fst
      (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
      (mem_representedStableMapNumericalFiber Y d) (stages s) deg u k (Equiv.swap i j)
      c (fun x => (hc x).1) (fun x => (hc x).2.1)
      (fun x t ht => (hc x).2.2 k t ht ht)
    have hsign : ((bulkKoszulSign (fun t => (deg t : ℤ)) (Equiv.swap i j) : ℤ) : ℂ) =
        (-1 : ℂ) ^ (nx * ny) := by
      rw [bulkKoszulSign_swap_adjacent _ i j rfl, hi, hj]
      by_cases h : Odd (nx * ny)
      · obtain ⟨h₁,h₂⟩ := Nat.odd_mul.mp h
        simp [h.neg_one_pow, Int.odd_natCast, h₁, h₂]
      · have hn : ¬ (Odd ny ∧ Odd nx) := fun h' => h (Nat.odd_mul.mpr h'.symm)
        simp [Int.odd_natCast, hn, (Nat.not_odd_iff_even.mp h).neg_one_pow]
    rw [hsign] at hcoef
    exact hcoef
  · have hi : L.get i = y := by simp [L, i, List.get_eq_getElem, List.getElem_append_right]
    dsimp only [v]
    rw [hi, component y ny hy]
    exact ⟨_, borelStageRestriction_of Z s ny (y ny)⟩
  · have hj : L.get j = x := by simp [L, j, List.get_eq_getElem, List.getElem_append_right]
    dsimp only [v]
    rw [hj, component x nx hx]
    exact ⟨_, borelStageRestriction_of Z s nx (x nx)⟩


variable (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
  [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
  (action : IsLoopTorusAction V)

local notation "H₂[" V "]" => torusBorelCohomology Bool (ComplexPoint (V).over)
local notation "GW[" V ", " a "]" => fun (δ : effectiveNumericalCurveClasses (V).structureMap)
  (v : List H₂[V]) => torusGromovWitten V a v.length δ v.get

/-- Exchanging two neighbouring homogeneous insertions multiplies an invariant for the rank-two torus
by the sign of the exchange. -/
@[blueprint "HodgeAtoms.torusGromovWitten_list_swap"]
theorem torusGromovWitten_list_swap (δ : effectiveNumericalCurveClasses V.structureMap)
    (l r : List H₂[V]) (x y : H₂[V]) (nx ny : ℕ)
    (hx : x ∈ torusBorelDegree Bool (ComplexPoint V.over) (nx : ℤ))
    (hy : y ∈ torusBorelDegree Bool (ComplexPoint V.over) (ny : ℤ)) :
    GW[V, action] δ (l ++ x :: y :: r) =
      (-1 : P) ^ (nx * ny) * GW[V, action] δ (l ++ y :: x :: r) := by
  apply torusGromovWitten_eq_of_value V action
  rw [isTorusGromovWittenValue_iff]
  intro a b
  letI : ModObj (T₁).X V.over :=
    Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom V.over
  letI := loopCocharacterAction a b (ComplexPoint V.over)
  letI := loopCocharacterAction_continuousSMul a b (ComplexPoint V.over)
  let R : H₂[V] → H₁[V] := fun z => torusBorelOneParameterRestriction a b (ComplexPoint V.over) z
  have transfer (n m : ℕ) (h : n = m) (u : Fin n → H₁[V]) (v : Fin m → H₁[V])
      (hu : ∀ i, u i = v (Fin.cast h i)) (p : Polynomial ℂ) :
      IsGeometricBorelDescendantValue V n δ u (fun _ => 0) p ↔
        IsGeometricBorelDescendantValue V m δ v (fun _ => 0) p := by
    subst m
    have huv : u = v := funext hu
    rw [huv]
  have restrict (z : List H₂[V]) (p : Polynomial ℂ) :
      IsGeometricBorelDescendantValue V z.length δ (fun i => R (z.get i)) (fun _ => 0) p ↔
        IsGeometricBorelDescendantValue V (z.map R).length δ (z.map R).get (fun _ => 0) p := by
    refine transfer _ _ (List.length_map R).symm _ _ ?_ p
    intro i
    simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  have hp := (isTorusGromovWittenValue_iff V _ δ (l ++ y :: x :: r).get _).mp
    (isTorusGromovWittenValue_torusGromovWitten V action _ δ _) a b
  rw [map_mul, map_pow, map_neg, map_one]
  apply (restrict (l ++ x :: y :: r) _).mpr
  have hq := (restrict (l ++ y :: x :: r) _).mp hp
  have mapped (u v : H₂[V]) (p : Polynomial ℂ) :
      IsGeometricBorelDescendantValue V ((l ++ u :: v :: r).map R).length δ
        ((l ++ u :: v :: r).map R).get (fun _ => 0) p ↔
      IsGeometricBorelDescendantValue V (l.map R ++ R u :: R v :: r.map R).length δ
        (l.map R ++ R u :: R v :: r.map R).get (fun _ => 0) p := by
    let val : List H₁[V] → Prop := fun z =>
      IsGeometricBorelDescendantValue V z.length δ z.get (fun _ => 0) p
    exact iff_of_eq (congrArg val (show (l ++ u :: v :: r).map R =
      l.map R ++ R u :: R v :: r.map R by rw [List.map_append, List.map_cons, List.map_cons]))
  apply (mapped x y _).mpr
  have hq' := (mapped y x _).mp hq
  exact isGeometricBorelDescendantValue_swap V δ (l.map R) (r.map R) (R x) (R y) nx ny
    (fun q h => Classical.byContradiction fun hne => h
      (torusBorelOneParameterRestriction_mem_degree a b _ nx x hx q hne))
    (fun q h => Classical.byContradiction fun hne => h
      (torusBorelOneParameterRestriction_mem_degree a b _ ny y hy q hne)) _ hq'

end HodgeAtoms
