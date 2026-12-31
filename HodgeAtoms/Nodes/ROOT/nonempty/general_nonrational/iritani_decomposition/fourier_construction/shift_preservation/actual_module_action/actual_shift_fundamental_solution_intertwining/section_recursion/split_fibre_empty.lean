module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.isLoopTorusAction
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreGrading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_class_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.insertion_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_classes_surjective
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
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

variable (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
  [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
  (action : IsLoopTorusAction V)

local notation "H₂[" V "]" => torusBorelCohomology Bool (ComplexPoint (V).over)
local notation "GW[" V ", " a "]" => fun (δ : effectiveNumericalCurveClasses (V).structureMap)
  (v : List H₂[V]) => torusGromovWitten V a v.length δ v.get

theorem torusGromovWitten_move_vanishing (δ : effectiveNumericalCurveClasses V.structureMap)
    (x z : H₂[V]) (nx : ℕ) (nz : ℤ)
    (hx : x ∈ torusBorelDegree Bool (ComplexPoint V.over) (nx : ℤ))
    (hz : z ∈ torusBorelDegree Bool (ComplexPoint V.over) nz)
    (h : ∀ y r, GW[V, action] δ (z :: y :: x :: r) = 0)
    (y : H₂[V]) (l r : List H₂[V]) :
    GW[V, action] δ ((y :: x :: l) ++ z :: r) = 0 := by
  have natDegree : ∀ (u : H₂[V]) (d : ℤ), u ∈ torusBorelDegree Bool (ComplexPoint V.over) d →
      ∃ n : ℕ, u ∈ torusBorelDegree Bool (ComplexPoint V.over) (n : ℤ) := by
    intro u d hu
    by_cases hd : 0 ≤ d
    · exact ⟨d.toNat, by rwa [Int.toNat_of_nonneg hd]⟩
    have hu0 : u = 0 := by
      rw [torusBorelDegree_mem_iff] at hu
      apply Subtype.ext
      funext n
      ext k
      rw [hu n k (by omega)]
      simp
    exact ⟨0, hu0.symm ▸ (torusBorelDegree Bool (ComplexPoint V.over) (0 : ℕ)).zero_mem⟩
  obtain ⟨m, hm⟩ := natDegree z nz hz
  letI := (torusBorelDegree_isInternal Bool (ComplexPoint V.over)).chooseDecomposition
  have step : ∀ (p q : List H₂[V]),
      (∀ a, GW[V, action] δ (p ++ z :: a :: q) = 0) →
      ∀ a, GW[V, action] δ (p ++ a :: z :: q) = 0 := by
    intro p q vanish a
    induction a using DirectSum.Decomposition.inductionOn (torusBorelDegree Bool (ComplexPoint V.over)) with
    | zero => exact torusGromovWitten_list_zero V action δ p (z :: q)
    | @homogeneous i a =>
      obtain ⟨n, hn⟩ := natDegree a i a.property
      exact (torusGromovWitten_list_swap V action δ p q a z n m hn hm).trans
        (by rw [vanish, mul_zero])
    | add a b ha hb =>
      exact (torusGromovWitten_list_add V action δ p (z :: q) a b).trans (by rw [ha, hb, add_zero])
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    exact (torusGromovWitten_list_swap V action δ [y] r x z nx m hx hm).trans
      ((congrArg (fun a : P => (-1 : P) ^ (nx * m) * a)
        (step [] (x :: r) (fun a => h a r) y)).trans (mul_zero _))
  | append_singleton l a ih =>
    change GW[V, action] δ (((y :: x :: l) ++ [a]) ++ z :: r) = 0
    rw [List.append_assoc]
    exact step (y :: x :: l) r (fun b => ih (b :: r)) a

variable (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

local notation "HE[" k ", " Y "]" => torusBorelCohomology Bool (SeidelSpace k (ComplexPoint (Y).over))
theorem seidelLeadingFibreVanishing (k : ℤ) (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (j : Y.over ⟶ E.variety.over)
    (hj : ∀ y, Point.map j y = E.points (seidelFibreInfinity k (ComplexPoint Y.over) y))
    [IsClosedImmersion j.left] :
    letI := E.action
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    ∀ (d : effectiveNumericalCurveClasses Y.structureMap)
      (b : SeidelFibreCohomology k (ComplexPoint Y.over))
      (y : H₂[E.variety]) (r : List H₂[E.variety]),
      GW[E.variety, E.isLoopTorusAction] (numericalInclusionPushforward j.left (Over.w j) d)
        (E.classes (seidelGysinInfinity k (ComplexPoint Y.over) b) ::
          y :: E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) :: r) = 0 := by
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  dsimp only
  intro d b y r
  let lift := Function.surjInv (seidelClasses_surjective Y E)
  have hl : ∀ a, E.classes (lift a) = a := Function.surjInv_eq _
  let x : Fin (r.length+2) → HE[k, Y] := Fin.cons (lift y)
    (Fin.cons (seidelGysinZero k (ComplexPoint Y.over) 1) (fun i => lift (r.get i)))
  have hf := seidel_fibre_class_infinity Y k action E j hj _ d b x
  refine Eq.trans ?_ (hf.trans ?_)
  · apply congrArg (torusGromovWitten E.variety E.isLoopTorusAction (r.length+3)
      (numericalInclusionPushforward j.left (Over.w j) d))
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (hl y).symm
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    simp only [Fin.cons_succ, x, hl]
    rfl
  · letI := seidelFibreModObj k Y
    letI := seidelFibreAction k (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
    let v : Fin (r.length+3) → SeidelFibreCohomology k (ComplexPoint Y.over) :=
      Fin.cons b (fun i => seidelRestrictInfinity k (ComplexPoint Y.over) (x i))
    let i : Fin (r.length+3) := (0 : Fin (r.length+1)).succ.succ
    have hi : v i = 0 := by
      simp only [v, i, x, Fin.cons_succ, Fin.cons_zero, seidelGysinZero_restrictInfinity]
    have hs := torusGromovWitten_smul Y (seidelFibre_isLoopTorusAction_public k Y action)
      (r.length+3) d v i 0
    have hz : (torusBorelParameterHom Bool (ComplexPoint Y.over) (0 : P)).val * v i = v i := by
      rw [hi, mul_zero]
    rw [hz, Function.update_eq_self, zero_mul] at hs
    exact hs

/-- An invariant of the Seidel bundle in a class of the fibre over infinity with one insertion pushed
forward from the fibre over infinity and one the class of the fibre over zero is zero. -/
@[blueprint "HodgeAtoms.seidelSplit_fibre_empty"]
theorem seidelSplit_fibre_empty (k : ℤ) (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (j : Y.over ⟶ E.variety.over)
    (hj : ∀ y, Point.map j y = E.points (seidelFibreInfinity k (ComplexPoint Y.over) y))
    [IsClosedImmersion j.left] :
    letI := E.action
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    let GW (ε : effectiveNumericalCurveClasses E.variety.structureMap)
        (v : List (torusBorelCohomology Bool (ComplexPoint E.variety.over))) : P :=
      torusGromovWitten E.variety E.isLoopTorusAction v.length ε v.get
    ∀ (d : effectiveNumericalCurveClasses Y.structureMap)
      (b : SeidelFibreCohomology k (ComplexPoint Y.over))
      (w : List HE[k, Y]) (y : torusBorelCohomology Bool (ComplexPoint E.variety.over)),
      GW (numericalInclusionPushforward j.left (Over.w j) d)
          (y :: E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) :: w.map E.classes ++
            [E.classes (seidelGysinInfinity k (ComplexPoint Y.over) b)]) = 0 := by
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  dsimp only
  intro d b w y
  have hx : (1 : SeidelFibreCohomology 0 (ComplexPoint Y.over)) ∈
      (seidelFibreGrading 0 (ComplexPoint Y.over)).piece 0 := by
    letI := seidelFibreAction 0 (ComplexPoint Y.over)
    change (1 : H₂[Y]) ∈ (torusBorelGrading Bool (ComplexPoint Y.over)).piece 0
    rw [torusBorelGrading_piece, torusBorelDegree_mem_iff]
    intro n j hj
    change (1 : OrdinaryCohomologyRing (torusBorelApproximation Bool (ComplexPoint Y.over) n) ℂ)
      j = 0
    rw [DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ (by
      intro h
      exact hj (by exact_mod_cast h))]
  letI := seidelFibreAction k (ComplexPoint Y.over)
  letI := (torusBorelDegree_isInternal Bool (ComplexPoint Y.over)).chooseDecomposition
  let p := y :: E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) :: w.map E.classes
  let δ := numericalInclusionPushforward j.left (Over.w j) d
  induction b using DirectSum.Decomposition.inductionOn (torusBorelDegree Bool (ComplexPoint Y.over)) with
  | zero =>
    rw [map_zero, map_zero]
    exact torusGromovWitten_list_zero E.variety E.isLoopTorusAction δ p []
  | @homogeneous i a =>
    have ha : (a : H₂[Y]) ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece i := by
      change (a : H₂[Y]) ∈ (torusBorelGrading Bool (ComplexPoint Y.over)).piece i
      rw [torusBorelGrading_piece]
      exact a.property
    exact torusGromovWitten_move_vanishing E.variety E.isLoopTorusAction δ _ _ 2 (i+2)
      (SeidelVariety.classes_mem_degree E (seidelGysinZero_mem_degree k _ hx))
      (SeidelVariety.classes_mem_degree E (seidelGysinInfinity_mem_degree k _ ha))
      (seidelLeadingFibreVanishing Y k action E j hj d a) y (w.map E.classes) []
  | add a b ha hb =>
    have hadd (u v : HE[k, Y]) : E.classes (u + v) = E.classes u + E.classes v :=
      E.classes.toRingHom.map_add' u v
    rw [map_add, hadd]
    exact (torusGromovWitten_list_add E.variety E.isLoopTorusAction δ p [] _ _).trans
      ((congrArg₂ (fun u v : P => u + v) ha hb).trans (add_zero _))

end HodgeAtoms
