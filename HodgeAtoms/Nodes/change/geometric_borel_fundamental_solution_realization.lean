module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.CategoryTheory.MarkovCategory.Basic
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.pairing_bijective
import HodgeAtoms.Nodes.def.iritani.borel_algebraic_basis
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

private theorem value_cast (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {d : effectiveNumericalCurveClasses Y.structureMap} {n m : ℕ} (h : n = m)
    {v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ}
    {w : Fin m → BorelCohomologyRing (ComplexPoint Y.over) ℂ} {a : Fin n → ℕ} {b : Fin m → ℕ}
    {p : Polynomial ℂ} (hv : ∀ i, v i = w (Fin.cast h i)) (ha : ∀ i, a i = b (Fin.cast h i))
    (hp : IsGeometricBorelDescendantValue Y n d v a p) :
    IsGeometricBorelDescendantValue Y m d w b p := by
  subst h
  obtain rfl : v = w := funext hv
  obtain rfl : a = b := funext ha
  exact hp

/-- Values which exist for all insertions and are additive and homogeneous in one slot define a
linear functional of that slot. -/
private theorem exists_slot_functional (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (a : Fin n → ℕ) (i : Fin n)
      (_ : ∀ v : Fin n → H, ∃ p, IsGeometricBorelDescendantValue Y n d v a p) (v : Fin n → H),
      ∃ f : Module.Dual (Polynomial ℂ) H, ∀ x,
        IsGeometricBorelDescendantValue Y n d (Function.update v i x) a (f x) := by
  intro H n d a i hex v
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  choose c hc using fun x : H => hex (Function.update v i x)
  refine ⟨{ toFun := c, map_add' := fun x y => ?_, map_smul' := fun r x => ?_ }, hc⟩
  · have h := geometricBorelDescendantValue_add Y n d _ _ a i _ _ (hc x) (hc y) (fun j hj => by
      rw [Function.update_of_ne hj, Function.update_of_ne hj])
    rw [Function.update_self, Function.update_self, Function.update_idem] at h
    exact geometricBorelDescendantValue_unique Y borelLambda_aeval_punit_injective n d _ a _ _
      (hc (x + y)) h
  · have h := geometricBorelDescendantValue_smul Y n d _ a i r _ (hc x)
    rw [Function.update_self, Function.update_idem] at h
    exact geometricBorelDescendantValue_unique Y borelLambda_aeval_punit_injective n d _ a _ _
      (hc (r • x)) h

/-- Equivariant formality and the geometric descendants supply the coefficient
data for the fundamental solution with respect to an actual homogeneous basis. -/
@[blueprint "geometric_borel_fundamental_solution_realization"]
theorem geometricBorelFundamentalSolutionRealization (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    let A := Polynomial ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    (∃ (N : ℕ) (basis : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∃ j, basis j = 1) ∧ ∀ j q, q ≠ degree j → (basis j) q = 0) ∧
    ∃ (pairing : H ≃ₗ[A] Module.Dual A H)
      (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H → Module.Dual A H),
      GeometricBorelFundamentalSolutionInputs Y pairing correlator := by
  intro H A
  let : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  refine ⟨borelHomogeneousBasis_of_algebraic_action Y _action, ?_⟩
  have hex := exists_geometricBorelDescendantValue Y _action
  have hex₃ : ∀ v : Fin 3 → H, ∃ p, IsGeometricBorelDescendantValue Y 3 0 v (fun _ => 0) p := by
    intro v
    obtain ⟨p, hp⟩ := hex 2 0 v 0
    exact ⟨p, value_cast Y rfl (fun _ => rfl) (fun _ => ite_self _) hp⟩
  have huniq := fun v p q => geometricBorelDescendantValue_unique Y
    borelLambda_aeval_punit_injective 3 0 v (fun _ => 0) p q
  choose P hP using fun x : H => exists_slot_functional Y 3 0 (fun _ => 0) 1 hex₃ ![x, 0, 1]
  have hP' : ∀ x y : H, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (P x y) := by
    intro x y
    have h := hP x y
    have e : Function.update ![x, 0, 1] 1 y = ![x, y, 1] := by
      funext i
      fin_cases i <;> rfl
    rwa [e] at h
  choose R hR using fun y : H => exists_slot_functional Y 3 0 (fun _ => 0) 0 hex₃ ![0, y, 1]
  have hRP : ∀ x y, P x y = R y x := by
    intro x y
    have h := hR y x
    have e : Function.update ![0, y, 1] 0 x = ![x, y, 1] := by
      funext i
      fin_cases i <;> rfl
    rw [e] at h
    exact huniq _ _ _ (hP' x y) h
  let L : H →ₗ[A] Module.Dual A H :=
    { toFun := P
      map_add' := fun x x' => LinearMap.ext fun y => by
        rw [LinearMap.add_apply, hRP, hRP, hRP, map_add]
      map_smul' := fun r x => LinearMap.ext fun y => by
        rw [RingHom.id_apply, LinearMap.smul_apply, hRP, hRP, map_smul] }
  have hL := geometricBorelPairing_bijective Y _action L hP'
  choose C hC using fun (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (xs : List H) =>
    exists_slot_functional Y (xs.length + 1) d (fun i => if i.val = xs.length then k else 0)
      (Fin.last _) (fun v => hex xs.length d v k) (Fin.snoc xs.get 0)
  refine ⟨LinearEquiv.ofBijective L hL, C, hP', fun d k xs b => ?_⟩
  refine value_cast Y (by simp) (fun i => ?_) (fun i => rfl) (hC d k xs b)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Function.update_self]
    simp
  · rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne, Fin.snoc_castSucc]
    simp

end HodgeAtoms
