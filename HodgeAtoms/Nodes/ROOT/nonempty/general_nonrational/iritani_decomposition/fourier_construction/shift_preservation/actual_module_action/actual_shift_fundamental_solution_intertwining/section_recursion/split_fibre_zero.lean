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
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibrePullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_class_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_constant_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_word
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_bijective
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift.api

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

variable (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

local notation "HE[" k ", " Y "]" => torusBorelCohomology Bool (SeidelSpace k (ComplexPoint (Y).over))

/-- The functional of the last insertion given by an invariant of the Seidel bundle in a class of the
fibre over zero, with one insertion pushed forward from that fibre, is dual to the push-forward of the
class of the fibre dual to the same correlator. -/
@[blueprint "HodgeAtoms.seidelSplit_fibre_zero"]
theorem seidelSplit_fibre_zero (k : ℤ) (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (j : Y.over ⟶ E.variety.over)
    (hj : ∀ y, Point.map j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y))
    [IsClosedImmersion j.left] :
    letI := E.action
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    let GW (ε : effectiveNumericalCurveClasses E.variety.structureMap)
        (v : List (torusBorelCohomology Bool (ComplexPoint E.variety.over))) : P :=
      torusGromovWitten E.variety E.isLoopTorusAction v.length ε v.get
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (a : H) (w : List H)
        (y : torusBorelCohomology Bool (ComplexPoint E.variety.over)),
      GW 0 [E.classes (seidelGysinZero k (ComplexPoint Y.over) (seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w))))), y, 1] =
        GW (numericalInclusionPushforward j.left (Over.w j) d)
          (E.classes (seidelGysinZero k (ComplexPoint Y.over) (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
            w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y]) := by
  refine fun B cor hin d a w y => ?_
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  letI := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  letI := seidelFibreModObj 0 Y
  letI := seidelFibreAction 0 (ComplexPoint Y.over)
  letI := seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)
  -- The class map of a Seidel variety is surjective: it is the pullback along the
  -- identification of the points, whose inverse is the pullback along its inverse.
  have hpeq : ∀ (t : Bool → ℂˣ) (x : SeidelSpace k (ComplexPoint Y.over)),
      (⟨E.points, E.points.continuous⟩ :
          C(SeidelSpace k (ComplexPoint Y.over), ComplexPoint E.variety.over)) (t • x) =
        (MonoidHom.id (Bool → ℂˣ)) t • E.points x := by
    intro t x
    rw [show ((MonoidHom.id (Bool → ℂˣ)) t • E.points x) =
        E.points (t • E.points.symm (E.points x)) from rfl,
      E.points.symm_apply_apply]
    simp only [ContinuousMap.coe_mk]
  have hsurj : Function.Surjective (fun z' : torusBorelCohomology Bool
      (SeidelSpace k (ComplexPoint Y.over)) => E.classes z') := by
    intro z
    refine ⟨torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
      ⟨E.points, E.points.continuous⟩ hpeq z, ?_⟩
    have hLI := torusBorelPullback_leftInverse (MonoidHom.id (Bool → ℂˣ)) continuous_id
      ⟨E.points, E.points.continuous⟩ hpeq (MonoidHom.id (Bool → ℂˣ)) continuous_id
      ⟨E.points.symm, E.points.symm.continuous⟩
      (fun t x => E.points.symm_apply_apply (t • E.points.symm x))
      (fun _ => rfl) (fun x => E.points.apply_symm_apply x)
    show E.classes (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
      ⟨E.points, E.points.continuous⟩ hpeq z) = z
    rw [SeidelVariety.classes_apply]
    exact hLI z
  obtain ⟨y', hy'⟩ := hsurj y
  obtain ⟨q, hq⟩ := (seidelFibreFromLoop_zero_bijective (ComplexPoint Y.over)).2
    (seidelRestrictZero k (ComplexPoint Y.over) y')
  -- The loop parameter is the parameter class of the second coordinate.
  have hloop : seidelFibreLoopParameter 0 (ComplexPoint Y.over) =
      (torusBorelParameterHom Bool (ComplexPoint Y.over)
        (MvPolynomial.X false)).val := by
    rw [seidelFibreLoopParameter_def]
    exact (congrArg Subtype.val (torusBorelParameterHom_X Bool (ComplexPoint Y.over) false)).symm
  have hC : ∀ b : BorelCohomologyRing (ComplexPoint Y.over) ℂ,
      seidelFibreFromLoop 0 (ComplexPoint Y.over) (Polynomial.C b) =
        seidelFibrePullback 0 (ComplexPoint Y.over) b := by
    intro b
    rw [seidelFibreFromLoop_apply]
    simp
  -- Additivity in a list slot, over the fibre.
  have hnorm : ∀ (v : List (SeidelFibreCohomology 0 (ComplexPoint Y.over))) (m : ℕ)
      (δ : effectiveNumericalCurveClasses Y.structureMap) (hm : v.length = m),
      torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) v.length δ v.get =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) m δ
          (fun i => v[i.val]'(by rw [hm]; exact i.isLt)) := by
    intro v m δ hm
    subst hm
    rfl
  have hupd : ∀ {n : ℕ} (l r : List (SeidelFibreCohomology 0 (ComplexPoint Y.over)))
      (z x : SeidelFibreCohomology 0 (ComplexPoint Y.over)) (hn : l.length < n)
      (hx : ∀ y : SeidelFibreCohomology 0 (ComplexPoint Y.over), (l ++ y :: r).length = n),
      (fun i : Fin n => (l ++ z :: r)[i.val]'(by rw [hx]; exact i.isLt)) =
        Function.update (fun i : Fin n => (l ++ x :: r)[i.val]'(by rw [hx]; exact i.isLt))
          ⟨l.length, hn⟩ z := by
    intro n l r z x hn hx
    funext i
    by_cases hi : i = ⟨l.length, hn⟩
    · subst i
      rw [Function.update_self]
      simp only [List.getElem_append_right (Nat.le_refl l.length), Nat.sub_self,
        List.getElem_cons_zero]
    rw [Function.update_of_ne hi]
    have ne : i.val ≠ l.length := fun he => hi (Fin.ext he)
    by_cases lt : i.val < l.length
    · simp only [List.getElem_append_left lt]
    · have le : l.length ≤ i.val := by omega
      have nz : i.val - l.length ≠ 0 := by omega
      simp only [List.getElem_append_right le, List.getElem_cons, dite_eq_right nz]
  have list_add : ∀ (δ : effectiveNumericalCurveClasses Y.structureMap)
      (l r : List (SeidelFibreCohomology 0 (ComplexPoint Y.over)))
      (x₁ x₂ : SeidelFibreCohomology 0 (ComplexPoint Y.over)),
      torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
          (l ++ (x₁ + x₂) :: r).length δ (l ++ (x₁ + x₂) :: r).get =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
            (l ++ x₁ :: r).length δ (l ++ x₁ :: r).get +
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
            (l ++ x₂ :: r).length δ (l ++ x₂ :: r).get := by
    intro δ l r x₁ x₂
    have hx : ∀ y : SeidelFibreCohomology 0 (ComplexPoint Y.over),
        (l ++ y :: r).length = l.length + (r.length + 1) := fun y => by simp
    rw [hnorm _ _ δ (hx _), hnorm _ _ δ (hx _), hnorm _ _ δ (hx _),
      hupd l r (x₁ + x₂) x₁ (by omega) hx, hupd l r x₂ x₁ (by omega) hx]
    have hg : (fun i : Fin (l.length + (r.length + 1)) =>
        (l ++ x₁ :: r)[i.val]'(by rw [hx]; exact i.isLt)) ⟨l.length, by omega⟩ = x₁ := by
      simp only [List.getElem_append_right (Nat.le_refl l.length), Nat.sub_self,
        List.getElem_cons_zero]
    have hupd1 : Function.update (fun i : Fin (l.length + (r.length + 1)) =>
        (l ++ x₁ :: r)[i.val]'(by rw [hx]; exact i.isLt)) ⟨l.length, by omega⟩ x₁ =
        (fun i : Fin (l.length + (r.length + 1)) =>
          (l ++ x₁ :: r)[i.val]'(by rw [hx]; exact i.isLt)) := by
      funext i
      by_cases hi : i = ⟨l.length, by omega⟩
      · subst hi
        rw [Function.update_self]
        exact hg.symm
      · rw [Function.update_of_ne hi]
    refine (torusGromovWitten_add Y (seidelFibre_isLoopTorusAction_public 0 Y action)
      (l.length + (r.length + 1)) δ _ ⟨l.length, by omega⟩ x₁ x₂).trans ?_
    congr 1
    exact congrArg _ hupd1
  -- The core identity for pullback classes, in list form.
  have core : ∀ b : BorelCohomologyRing (ComplexPoint Y.over) ℂ,
      torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
          ([seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w)))] ++
            seidelFibrePullback 0 (ComplexPoint Y.over) b :: [1]).length 0
          ([seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w)))] ++
            seidelFibrePullback 0 (ComplexPoint Y.over) b :: [1]).get =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
          ((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
            [seidelFibrePullback 0 (ComplexPoint Y.over) b]).length d
          (((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
            [seidelFibrePullback 0 (ComplexPoint Y.over) b]).get) := by
    intro b
    have hp2 : IsGeometricBorelDescendantValue Y ((a :: w) ++ [b]).length d
        ((a :: w) ++ [b]).get (fun _ => 0) (cor d 0 (a :: w) b) := by
      convert hin.2 d 0 (a :: w) b using 1
      funext i
      split_ifs <;> rfl
    have hc1 := seidel_fibre_constant_value Y 0 action 3 0
      ![B.symm (cor d 0 (a :: w)), b, 1] (B (B.symm (cor d 0 (a :: w))) b) (hin.1 _ b)
    have hc2 := seidel_fibre_constant_value Y 0 action ((a :: w) ++ [b]).length d
      ((a :: w) ++ [b]).get (cor d 0 (a :: w) b) hp2
    simp only [Int.cast_zero, MvPolynomial.C_0, zero_mul, sub_zero] at hc1 hc2
    rw [LinearEquiv.apply_symm_apply] at hc1
    have hget1 : (fun i => seidelFibrePullback 0 (ComplexPoint Y.over)
        (![B.symm (cor d 0 (a :: w)), b, 1] i)) =
        ([seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w)))] ++
          seidelFibrePullback 0 (ComplexPoint Y.over) b :: [1]).get := by
      funext i
      fin_cases i <;> simp
    have hlen : ((a :: w) ++ [b]).length =
        ((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
            w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
          [seidelFibrePullback 0 (ComplexPoint Y.over) b]).length := by simp
    have hnormF : ∀ {n m : ℕ} (v : Fin n → SeidelFibreCohomology 0 (ComplexPoint Y.over))
        (δ : effectiveNumericalCurveClasses Y.structureMap) (h : n = m),
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) n δ v =
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) m δ
            (fun i => v (Fin.cast h.symm i)) := by
      intro n m v δ h
      subst h
      rfl
    have hget2 : (fun i => seidelFibrePullback 0 (ComplexPoint Y.over)
        (((a :: w) ++ [b]).get (Fin.cast hlen.symm i))) =
        ((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
            w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
          [seidelFibrePullback 0 (ComplexPoint Y.over) b]).get := by
      funext i
      have hilt := i.isLt
      simp only [List.get_eq_getElem, Fin.val_cast]
      by_cases h0 : i.val = 0
      · obtain rfl : i = ⟨0, by simp⟩ := Fin.ext h0
        simp
      · by_cases h1 : i.val < w.length + 1
        · have h2 : i.val < (a :: w).length := by
            simp only [List.length_cons]
            omega
          have h3 : i.val < (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))).length := by
            simp only [List.length_cons, List.length_map]
            omega
          rw [List.getElem_append_left h2, List.getElem_append_left h3]
          obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
          simp only [hj, List.getElem_cons_succ, List.getElem_map]
        · have h2 : (a :: w).length ≤ i.val := by
            simp only [List.length_cons]
            omega
          have h3 : (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))).length ≤ i.val := by
            simp only [List.length_cons, List.length_map]
            omega
          have hlen2 : ((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
              [seidelFibrePullback 0 (ComplexPoint Y.over) b]).length = w.length + 2 := by
            simp
          have hlast : i.val = w.length + 1 := by
            have h2' : i.val < w.length + 2 := hlen2 ▸ i.isLt
            omega
          rw [List.getElem_append_right h2, List.getElem_append_right h3]
          have e1 : i.val - (a :: w).length = 0 := by
            simp only [List.length_cons]
            omega
          have e2 : i.val - (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))).length = 0 := by
            simp only [List.length_cons, List.length_map]
            omega
          simp only [e1, e2, List.getElem_cons_zero]
    rw [hget1] at hc1
    rw [hnormF _ d hlen, hget2] at hc2
    exact hc1.trans hc2.symm
  -- Extend the core identity from pullback classes to every fibre class.
  have key : ∀ q : Polynomial (BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
          ((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
            [seidelFibreFromLoop 0 (ComplexPoint Y.over) q]).length d
          (((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
            [seidelFibreFromLoop 0 (ComplexPoint Y.over) q]).get) =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
          ([seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w)))] ++
            seidelFibreFromLoop 0 (ComplexPoint Y.over) q :: [1]).length 0
          ([seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w)))] ++
            seidelFibreFromLoop 0 (ComplexPoint Y.over) q :: [1]).get := by
    intro q
    induction q using Polynomial.induction_on with
    | C b =>
        rw [hC b]
        exact (core b).symm
    | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, list_add, list_add, ih₁, ih₂]
    | monomial n b ih =>
        have hX : seidelFibreFromLoop 0 (ComplexPoint Y.over) Polynomial.X =
            (torusBorelParameterHom Bool (ComplexPoint Y.over)
              (MvPolynomial.X false)).val := by
          simp [seidelFibreFromLoop_apply, hloop]
        have hpow : (torusBorelParameterHom Bool (ComplexPoint Y.over)
              ((MvPolynomial.X false) ^ (n + 1))).val =
            ((torusBorelParameterHom Bool (ComplexPoint Y.over)
              (MvPolynomial.X false)).val) ^ (n + 1) := by
          simp [map_pow]
        have hz : seidelFibreFromLoop 0 (ComplexPoint Y.over)
              (Polynomial.C b * Polynomial.X ^ (n + 1)) =
            (torusBorelParameterHom Bool (ComplexPoint Y.over)
              ((MvPolynomial.X false) ^ (n + 1))).val *
              seidelFibrePullback 0 (ComplexPoint Y.over) b := by
          rw [map_mul, hC b, map_pow, hX, hpow]
          have hc := Subalgebra.mem_center_iff.mp
            (torusBorelParameterHom Bool (ComplexPoint Y.over)
              ((MvPolynomial.X false) ^ (n + 1))).2
            (seidelFibrePullback 0 (ComplexPoint Y.over) b)
          rw [hpow] at hc
          exact hc
        rw [hz,
          torusGromovWitten_list_smul Y (seidelFibre_isLoopTorusAction_public 0 Y action)
            d _ [] _ _,
          torusGromovWitten_list_smul Y (seidelFibre_isLoopTorusAction_public 0 Y action)
            0 _ [1] _ _,
          core b]
  -- The left-hand side as a fibre invariant.
  have hLHS := seidel_fibre_class_zero Y k action E j hj 2 0
    (seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w)))) ![y', 1]
  rw [map_zero] at hLHS
  have hconsL : Fin.cons
      (E.classes (seidelGysinZero k (ComplexPoint Y.over)
        (seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w))))))
      (fun i => E.classes (![y', 1] i)) =
      [E.classes (seidelGysinZero k (ComplexPoint Y.over)
          (seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w))))),
        y, 1].get := by
    funext i
    fin_cases i
    · simp
    · simp [hy']
    · exact map_one _
  rw [hconsL] at hLHS
  have hconsL2 : Fin.cons
      (seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w))))
      (fun i => seidelRestrictZero k (ComplexPoint Y.over) (![y', 1] i)) =
      [seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (a :: w))),
        seidelRestrictZero k (ComplexPoint Y.over) y', 1].get := by
    funext i
    fin_cases i
    · simp
    · simp
    · exact map_one _
  rw [hconsL2] at hLHS
  -- The right-hand side as a fibre invariant.
  have hcast : w.length + 1 =
      ((w.map (seidelBulkLift k (ComplexPoint Y.over))) ++ [y']).length := by simp
  have hlenE : w.length + 1 + 1 =
      (E.classes (seidelGysinZero k (ComplexPoint Y.over)
          (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
        w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++
          [y]).length := by
    simp
  have hlenF : w.length + 1 + 1 =
      ((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
          w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
        [seidelRestrictZero k (ComplexPoint Y.over) y']).length := by
    simp
  have hRHS := seidel_fibre_class_zero Y k action E j hj (w.length + 1) d
    (seidelFibrePullback 0 (ComplexPoint Y.over) a)
    (fun i => ((w.map (seidelBulkLift k (ComplexPoint Y.over))) ++ [y']).get
      (Fin.cast hcast i))
  have keyR1 : ∀ i : Fin (w.length + 1 + 1), (Fin.cons
      (E.classes (seidelGysinZero k (ComplexPoint Y.over)
        (seidelFibrePullback 0 (ComplexPoint Y.over) a)))
      (fun i => E.classes (((w.map (seidelBulkLift k (ComplexPoint Y.over))) ++ [y']).get
        (Fin.cast hcast i))) :
      Fin (w.length + 1 + 1) → torusBorelCohomology Bool (ComplexPoint E.variety.over)) i =
      (E.classes (seidelGysinZero k (ComplexPoint Y.over)
          (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
        w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y]).get
        (Fin.cast hlenE i) := by
      rw [Fin.forall_fin_succ]
      constructor
      · simp
      · intro j
        have hjlt := j.isLt
        simp only [Fin.cons_succ, List.get_eq_getElem, Fin.val_cast, Fin.val_succ]
        by_cases hj : j.val < w.length
        · have h2 : j.val < (w.map (seidelBulkLift k (ComplexPoint Y.over))).length := by
            simp only [List.length_map]
            exact hj
          have h3 : j.val + 1 < (E.classes (seidelGysinZero k (ComplexPoint Y.over)
              (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
              w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x))).length := by
            simp only [List.length_cons, List.length_map]
            omega
          rw [List.getElem_append_left h2, List.getElem_append_left h3,
            List.getElem_cons_succ, List.getElem_map, List.getElem_map]
        · have hjeq : j.val = w.length := by omega
          have h2 : (w.map (seidelBulkLift k (ComplexPoint Y.over))).length ≤ j.val := by
            simp only [List.length_map]
            omega
          have h3 : (E.classes (seidelGysinZero k (ComplexPoint Y.over)
              (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
              w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x))).length ≤
              j.val + 1 := by
            simp only [List.length_cons, List.length_map]
            omega
          rw [List.getElem_append_right h2, List.getElem_append_right h3]
          have e1 : j.val - (w.map (seidelBulkLift k (ComplexPoint Y.over))).length = 0 := by
            simp only [List.length_map]
            omega
          have e2 : j.val + 1 - (E.classes (seidelGysinZero k (ComplexPoint Y.over)
              (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
              w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x))).length =
              0 := by
            simp only [List.length_cons, List.length_map]
            omega
          simp only [e1, e2, List.getElem_cons_zero]
          exact hy'
  have keyR2 : ∀ i : Fin (w.length + 1 + 1), (Fin.cons
      (seidelFibrePullback 0 (ComplexPoint Y.over) a)
      (fun i => seidelRestrictZero k (ComplexPoint Y.over)
        (((w.map (seidelBulkLift k (ComplexPoint Y.over))) ++ [y']).get
          (Fin.cast hcast i))) :
      Fin (w.length + 1 + 1) → SeidelFibreCohomology 0 (ComplexPoint Y.over)) i =
      ((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
          w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
        [seidelRestrictZero k (ComplexPoint Y.over) y']).get (Fin.cast hlenF i) := by
      rw [Fin.forall_fin_succ]
      constructor
      · simp
      · intro j
        have hjlt := j.isLt
        simp only [Fin.cons_succ, List.get_eq_getElem, Fin.val_cast, Fin.val_succ]
        by_cases hj : j.val < w.length
        · have h2 : j.val < (w.map (seidelBulkLift k (ComplexPoint Y.over))).length := by
            simp only [List.length_map]
            exact hj
          have h3 : j.val + 1 < (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))).length := by
            simp only [List.length_cons, List.length_map]
            omega
          rw [List.getElem_append_left h2, List.getElem_append_left h3,
            List.getElem_cons_succ, List.getElem_map, List.getElem_map,
            seidelBulkLift_restrictZero]
        · have hjeq : j.val = w.length := by omega
          have h2 : (w.map (seidelBulkLift k (ComplexPoint Y.over))).length ≤ j.val := by
            simp only [List.length_map]
            omega
          have h3 : (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))).length ≤ j.val + 1 := by
            simp only [List.length_cons, List.length_map]
            omega
          rw [List.getElem_append_right h2, List.getElem_append_right h3]
          have e1 : j.val - (w.map (seidelBulkLift k (ComplexPoint Y.over))).length = 0 := by
            simp only [List.length_map]
            omega
          have e2 : j.val + 1 - (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              w.map (seidelFibrePullback 0 (ComplexPoint Y.over))).length = 0 := by
            simp only [List.length_cons, List.length_map]
            omega
          simp only [e1, e2, List.getElem_cons_zero]
  have hnormF : ∀ {n m : ℕ} (v : Fin n → SeidelFibreCohomology 0 (ComplexPoint Y.over))
      (δ : effectiveNumericalCurveClasses Y.structureMap) (h : n = m),
      torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) n δ v =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) m δ
          (fun i => v (Fin.cast h.symm i)) := by
    intro n m v δ h
    subst h
    rfl
  have hnormE : ∀ {n m : ℕ}
      (v : Fin n → torusBorelCohomology Bool (ComplexPoint E.variety.over))
      (ε : effectiveNumericalCurveClasses E.variety.structureMap) (h : n = m),
      torusGromovWitten E.variety E.isLoopTorusAction n ε v =
        torusGromovWitten E.variety E.isLoopTorusAction m ε
          (fun i => v (Fin.cast h.symm i)) := by
    intro n m v ε h
    subst h
    rfl
  have hRHS2 : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
        (w.length + 1 + 1) d
        (Fin.cons (seidelFibrePullback 0 (ComplexPoint Y.over) a)
          (fun i => seidelRestrictZero k (ComplexPoint Y.over)
            (((w.map (seidelBulkLift k (ComplexPoint Y.over))) ++ [y']).get
              (Fin.cast hcast i)))) =
      torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
        ((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
            w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
          [seidelRestrictZero k (ComplexPoint Y.over) y']).length d
        (((seidelFibrePullback 0 (ComplexPoint Y.over) a ::
            w.map (seidelFibrePullback 0 (ComplexPoint Y.over))) ++
          [seidelRestrictZero k (ComplexPoint Y.over) y']).get) := by
    rw [hnormF _ d hlenF]
    congr 1
    funext i
    exact keyR2 (Fin.cast hlenF.symm i)
  have hRHS1 : torusGromovWitten E.variety E.isLoopTorusAction
        (E.classes (seidelGysinZero k (ComplexPoint Y.over)
            (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
          w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++
            [y]).length
        (numericalInclusionPushforward j.left (Over.w j) d)
        ((E.classes (seidelGysinZero k (ComplexPoint Y.over)
            (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
          w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y]).get) =
      torusGromovWitten E.variety E.isLoopTorusAction (w.length + 1 + 1)
        (numericalInclusionPushforward j.left (Over.w j) d)
        (Fin.cons (E.classes (seidelGysinZero k (ComplexPoint Y.over)
            (seidelFibrePullback 0 (ComplexPoint Y.over) a)))
          (fun i => E.classes (((w.map (seidelBulkLift k (ComplexPoint Y.over))) ++ [y']).get
            (Fin.cast hcast i)))) := by
    rw [hnormE _ _ hlenE.symm]
    congr 1
    funext i
    exact (keyR1 i).symm
  rw [← hq] at hLHS hRHS2
  exact hLHS.trans ((key q).symm.trans (hRHS2.symm.trans (hRHS1.trans hRHS).symm))

end HodgeAtoms
