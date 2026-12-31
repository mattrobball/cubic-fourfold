module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.empty_torus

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

variable (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
  [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
  (action : IsLoopTorusAction V)

local notation "H₂[" V "]" => torusBorelCohomology Bool (ComplexPoint (V).over)
local notation "GW[" V ", " a "]" => fun (δ : effectiveNumericalCurveClasses (V).structureMap)
  (v : List H₂[V]) => torusGromovWitten V a v.length δ v.get

omit [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)] in
private theorem word_update {n : ℕ} (l r : List H₂[V]) (z : H₂[V]) (x : H₂[V])
    (hn : l.length < n) (hx : ∀ y : H₂[V], (l ++ y :: r).length = n) :
    (fun i : Fin n => (l ++ z :: r)[i.val]'(by rw [hx]; exact i.isLt)) =
      Function.update (fun i : Fin n => (l ++ x :: r)[i.val]'(by rw [hx]; exact i.isLt))
        ⟨l.length, hn⟩ z := by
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

private theorem word_normalize (δ : effectiveNumericalCurveClasses V.structureMap) (v : List H₂[V])
    (m : ℕ) (hm : v.length = m) :
    torusGromovWitten V action v.length δ v.get =
      torusGromovWitten V action m δ (fun i => v[i.val]'(by rw [hm]; exact i.isLt)) := by
  subst m
  rfl

/-- The invariants with insertions a list are linear over the parameters in each place. -/
@[blueprint "HodgeAtoms.torusGromovWitten_list_smul"]
theorem torusGromovWitten_list_smul (δ : effectiveNumericalCurveClasses V.structureMap)
    (l r : List H₂[V]) (x : H₂[V]) (f : P) :
    torusGromovWitten V action
        (l ++ ((torusBorelParameterHom Bool (ComplexPoint V.over) f).val * x) :: r).length δ
        (l ++ ((torusBorelParameterHom Bool (ComplexPoint V.over) f).val * x) :: r).get =
      f * torusGromovWitten V action (l ++ x :: r).length δ (l ++ x :: r).get := by
  have hx : ∀ y : H₂[V], (l ++ y :: r).length = l.length + (r.length + 1) := by
    intro y
    simp
  rw [word_normalize V action δ _ _ (hx _), word_normalize V action δ _ _ (hx x),
    word_update V l r _ x (by omega) hx]
  have h := torusGromovWitten_smul V action (l.length + (r.length + 1)) δ
    (fun i => (l ++ x :: r)[i.val]'(by rw [hx]; exact i.isLt)) ⟨l.length, by omega⟩ f
  have hg : (l ++ x :: r)[l.length]'(by rw [hx]; omega) = x := by
    simp only [List.getElem_append_right (Nat.le_refl l.length), Nat.sub_self,
      List.getElem_cons_zero]
  simp only [hg] at h
  exact h

/-- An invariant with one insertion equal to zero is zero. -/
@[blueprint "HodgeAtoms.torusGromovWitten_list_zero"]
theorem torusGromovWitten_list_zero (δ : effectiveNumericalCurveClasses V.structureMap)
    (l r : List H₂[V]) :
    torusGromovWitten V action (l ++ 0 :: r).length δ (l ++ 0 :: r).get = 0 := by
  have h := torusGromovWitten_list_smul V action δ l r 0 0
  rw [zero_mul, mul_zero] at h
  exact h

/-- The invariants of a numerical class which contains no stable map are zero. -/
@[blueprint "HodgeAtoms.torusGromovWitten_eq_zero_of_isEmpty"]
theorem torusGromovWitten_eq_zero_of_isEmpty (n : ℕ)
    (δ : effectiveNumericalCurveClasses V.structureMap)
    (h : IsEmpty (representedStableMapNumericalFiber V δ)) (v : Fin n → H₂[V]) :
    torusGromovWitten V action n δ v = 0 :=
  torusGromovWitten_eq_of_value V action n δ v 0
    (isTorusGromovWittenValue_zero_of_empty_fiber V action n δ h v)

/-- The invariants with insertions a list are additive in each place. -/
theorem torusGromovWitten_list_add (δ : effectiveNumericalCurveClasses V.structureMap)
    (l r : List H₂[V]) (x y : H₂[V]) :
    GW[V, action] δ (l ++ (x + y) :: r) =
      GW[V, action] δ (l ++ x :: r) + GW[V, action] δ (l ++ y :: r) := by
  have hx : ∀ z : H₂[V], (l ++ z :: r).length = l.length + (r.length + 1) := by
    intro z
    simp
  show torusGromovWitten V action (l ++ (x + y) :: r).length δ (l ++ (x + y) :: r).get =
    torusGromovWitten V action (l ++ x :: r).length δ (l ++ x :: r).get +
      torusGromovWitten V action (l ++ y :: r).length δ (l ++ y :: r).get
  rw [word_normalize V action δ _ _ (hx _), word_normalize V action δ _ _ (hx x),
    word_normalize V action δ _ _ (hx y), word_update V l r (x + y) x (by omega) hx,
    word_update V l r y x (by omega) hx]
  have h := torusGromovWitten_add V action (l.length + (r.length + 1)) δ
    (fun i => (l ++ x :: r)[i.val]'(by rw [hx]; exact i.isLt)) ⟨l.length, by omega⟩ x y
  have hg1 : (l ++ x :: r)[l.length]'(by rw [hx]; omega) = x := by
    simp only [List.getElem_append_right (Nat.le_refl l.length), Nat.sub_self,
      List.getElem_cons_zero]
  have hupd : Function.update
      (fun i : Fin (l.length + (r.length + 1)) => (l ++ x :: r)[i.val]'(by rw [hx]; exact i.isLt))
      ⟨l.length, by omega⟩ x =
      (fun i : Fin (l.length + (r.length + 1)) => (l ++ x :: r)[i.val]'(by rw [hx]; exact i.isLt)) := by
    funext i
    by_cases hi : i = ⟨l.length, by omega⟩
    · subst hi
      rw [Function.update_self]
      exact hg1.symm
    · rw [Function.update_of_ne hi]
  rw [hupd] at h
  exact h

end HodgeAtoms
