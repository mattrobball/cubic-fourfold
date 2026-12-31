module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.fundamental_solution_normalization.fixed_rational_cup
import Mathlib.LinearAlgebra.Multilinear.Curry

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "HQ" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))

/-- Multilinear forms on the complex cohomology which agree on rational classes are equal. -/
private theorem multilinear_ext' {n : ℕ}
    (F G : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => HC) ℂ)
    (h : ∀ x : Fin n → HQ, F (toC ∘ x) = G (toC ∘ x)) : F = G := by
  have h1 := fun x => complexDescendantCorrelator_rational Y n (fun _ => 0) 0 x
  have h2 : ∀ x : Fin n → HQ, (complexDescendantCorrelator Y n (fun _ => 0) 0 + (F - G)) (toC ∘ x) =
      ((descendantCorrelators Y n (fun _ => 0)).2 0 x : ℚ) := by
    intro x
    rw [MultilinearMap.add_apply, MultilinearMap.sub_apply, h x, sub_self, add_zero]
    exact h1 x
  have h3 := (existsUnique_complexDescendantCorrelator Y n (fun _ => 0) 0).unique h2 h1
  exact sub_eq_zero.mp (add_eq_left.mp h3)

/-- The rational three-pointed correlators in degree zero with a cotangent power at the last
marking, by a linear form on the cohomology ring. -/
private theorem exists_integral : ∃ I : HQ →ₗ[ℚ] ℚ, ∀ (k : ℕ) (a w c : HQ),
    (descendantCorrelators Y 3 (Fin.snoc (fun _ : Fin 2 => 0) k)).2 0 ![a, w, c] =
      if k = 0 then I (a * w * c) else 0 := by
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  refine ⟨(rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv fun d =>
    (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) d).toLinearEquiv).symm.toLinearMap,
    fun k a w c => ?_⟩
  have h := fundamentalSolutionNormalization_fixedRationalCup Y 1 le_rfl k (fun _ => w) a c
  have h1 : (fun i : Fin (1 + 2) => if i = Fin.last (1 + 1) then k else 0) =
      (Fin.snoc (fun _ : Fin 2 => 0) k : Fin 3 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have h2 : (Fin.cons a (Fin.snoc (α := fun _ => HQ) (fun _ : Fin 1 => w) c) : Fin (1 + 2) → HQ) =
      ![a, w, c] := by
    funext i
    fin_cases i <;> rfl
  have h3 : (List.ofFn fun _ : Fin 1 => w).prod = w := by
    simp
  dsimp only at h
  rw [h1, h2, h3] at h
  rw [descendantNumericalCorrelator_zero]
  exact h


/-- The three-pointed correlators in degree zero, and the compatibility of the pairing with the
cup product. -/
private theorem degree_zero_aux (B : HC ≃ₗ[ℂ] Module.Dual ℂ HC) (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC → Module.Dual ℂ HC) (hIn : OrdinaryFundamentalSolutionInputs Y B cor) :
    (∀ (k : ℕ) (x y z : HC), cor 0 k [x, y] z = if k = 0 then B (x * y) z else 0) ∧
      ∀ x y z : HC, B (x * y) z = B x (y * z) := by
  obtain ⟨I, hI⟩ := exists_integral Y
  have hB : ∀ x y : HQ, B (toC x) (toC y) = (I (x * y) : ℚ) := by
    intro x y
    have h0 : (fun _ : Fin 3 => 0) = (Fin.snoc (fun _ : Fin 2 => 0) 0 : Fin 3 → ℕ) := by
      funext i
      fin_cases i <;> rfl
    rw [hIn.1 x y, h0, hI, ite_eq_left rfl, mul_one]
  let G : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => HC) ℂ :=
    (LinearMap.compMultilinearMap B.toLinearMap
      (MultilinearMap.mkPiAlgebraFin ℂ 2 HC)).uncurryRight
  have hG : ∀ x : Fin 3 → HC, G x = B (x 0 * x 1) (x 2) := by
    intro x
    show B (MultilinearMap.mkPiAlgebraFin ℂ 2 HC (Fin.init x)) (x (Fin.last 2)) = _
    rw [MultilinearMap.mkPiAlgebraFin_apply]
    congr 2
    simp [List.ofFn_succ, Fin.init]
  let G' : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => HC) ℂ :=
    LinearMap.uncurryLeft (M := fun _ : Fin 3 => HC)
      { toFun := fun x => (B x).compMultilinearMap (MultilinearMap.mkPiAlgebraFin ℂ 2 HC)
        map_add' := fun x y => by
          ext v
          simp
        map_smul' := fun c x => by
          ext v
          simp }
  have hG' : ∀ x : Fin 3 → HC, G' x = B (x 0) (x 1 * x 2) := by
    intro x
    show B (x 0) (MultilinearMap.mkPiAlgebraFin ℂ 2 HC (Fin.tail x)) = _
    rw [MultilinearMap.mkPiAlgebraFin_apply]
    congr 1
    simp [List.ofFn_succ, Fin.tail]
  have hGrat : ∀ x : Fin 3 → HQ, G (toC ∘ x) = (I (x 0 * x 1 * x 2) : ℚ) := by
    intro x
    rw [hG]
    show B (toC (x 0) * toC (x 1)) (toC (x 2)) = _
    rw [← rationalToComplexMap_mul, hB]
  have hGG' : G = G' := multilinear_ext' Y _ _ fun x => by
    rw [hGrat, hG']
    show _ = B (toC (x 0)) (toC (x 1) * toC (x 2))
    rw [← rationalToComplexMap_mul, hB, mul_assoc]
  refine ⟨fun k x y z => ?_, fun x y z => ?_⟩
  · let C : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => HC) ℂ :=
      complexDescendantCorrelator Y 3 (Fin.snoc (fun _ : Fin 2 => 0) k) 0
    let G₁ : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => HC) ℂ :=
      if k = 0 then G else 0
    have hG₁ : ∀ x, G₁ x = if k = 0 then G x else 0 := by
      intro x
      dsimp only [G₁]
      split_ifs
      · rfl
      · rfl
    have hC : C = G₁ := multilinear_ext' Y _ _ fun x => by
      refine (complexDescendantCorrelator_rational Y _ _ 0 x).trans ?_
      have hx : x = ![x 0, x 1, x 2] := by
        funext i
        fin_cases i <;> rfl
      rw [hG₁, hGrat, hx, hI]
      split_ifs
      · rfl
      · exact Rat.cast_zero
    have h1 : [x, y] = List.ofFn ![x, y] := by simp [List.ofFn_succ]
    rw [h1, ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn]
    have h2 : (Fin.snoc (α := fun _ => HC) ![x, y] z : Fin 3 → HC) = ![x, y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [h2]
    show C ![x, y, z] = _
    rw [hC, hG₁, hG]
    rfl
  · have h := congrArg (fun M : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => HC) ℂ =>
      M ![x, y, z]) hGG'
    change G ![x, y, z] = G' ![x, y, z] at h
    rw [hG, hG'] at h
    exact h

/-- The three-pointed correlators in degree zero with a cotangent power at the last marking. -/
theorem cor_zero_pair (B : HC ≃ₗ[ℂ] Module.Dual ℂ HC) (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC → Module.Dual ℂ HC) (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (k : ℕ) (x y z : HC) :
    cor 0 k [x, y] z = if k = 0 then B (x * y) z else 0 :=
  (degree_zero_aux Y B cor hIn).1 k x y z

/-- The pairing is compatible with the cup product. -/
theorem pairing_mul_assoc (B : HC ≃ₗ[ℂ] Module.Dual ℂ HC) (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC → Module.Dual ℂ HC) (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (x y z : HC) : B (x * y) z = B x (y * z) :=
  (degree_zero_aux Y B cor hIn).2 x y z

end HodgeAtoms
