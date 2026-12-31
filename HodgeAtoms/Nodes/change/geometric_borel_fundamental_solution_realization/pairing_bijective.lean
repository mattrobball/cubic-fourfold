module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.pairing_bijective.polynomial_pairing
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.pairing_bijective.constant_term
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_algebraic_basis
import HodgeAtoms.Nodes.def.iritani.borel_graded_lambda_exact
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_surjective
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_injective_low
import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.integral_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A Borel class which restricts to zero on the fibre is a multiple of the parameter. -/
private theorem exists_smul_X_of_res_eq_zero (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (u : BorelCohomologyRing Z ℂ) (hu : borelGlobalRes Z u = 0) :
    ∃ v, u = borelLambda Z ℂ * v := by
  classical
  obtain ⟨lam, hX, hk⟩ := borelGradedLambdaExact Z
  let A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)
  have hres (j : ℕ) : borelStageRes Z j j (u j) = 0 := by
    let ρ : A j →ₗ[ℂ] ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type) :=
      borelStageRes Z j j
    have hc : ∀ w : BorelCohomologyRing Z ℂ, (borelGlobalRes Z w) j = ρ (w j) := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
      | of i a =>
        rw [borelGlobalRes_of]
        by_cases hij : i = j
        · subst hij
          rw [DirectSum.of_eq_same]
          exact (congrArg ρ (DirectSum.of_eq_same i a)).symm
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
          exact ((congrArg ρ (DirectSum.of_eq_of_ne (β := A) i j a (Ne.symm hij))).trans
            (map_zero ρ)).symm
      | add a b ha hb => rw [map_add, DirectSum.add_apply, ha, hb, ← map_add]; rfl
    exact (hc u).symm.trans (by rw [hu, DirectSum.zero_apply])
  have hj (j : ℕ) : ∃ v : BorelCohomologyRing Z ℂ, DirectSum.of A j (u j) = borelLambda Z ℂ * v := by
    match j with
    | 0 =>
      refine ⟨0, ?_⟩
      rw [mul_zero]
      have h0 : u 0 = 0 := borelStageRes_injective_low Z 0 0 (by decide) (by decide)
        ((hres 0).trans (map_zero _).symm)
      exact (congrArg (DirectSum.of A 0) h0).trans (map_zero _)
    | 1 =>
      refine ⟨0, ?_⟩
      rw [mul_zero]
      have h0 : u 1 = 0 := borelStageRes_injective_low Z 1 1 (by decide) (by decide)
        ((hres 1).trans (map_zero _).symm)
      exact (congrArg (DirectSum.of A 1) h0).trans (map_zero _)
    | k + 2 =>
      have hm : u (k + 2) ∈ LinearMap.range (lam k) := by rw [← hk]; exact hres (k + 2)
      obtain ⟨w, hw⟩ := hm
      refine ⟨DirectSum.of A k w, ?_⟩
      rw [← hw]
      refine (hX k w).symm.trans ?_
      change Polynomial.aeval (R := ℂ) (borelLambda Z ℂ) Polynomial.X * DirectSum.of A k w = _
      rw [Polynomial.aeval_X]
  choose v hv using hj
  refine ⟨∑ j ∈ DFinsupp.support u, v j, ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun j _ => hv j)]
  exact (DirectSum.sum_support_of u).symm

/-- If the parameter is regular, restriction to the fibre is surjective. -/
private theorem borelGlobalRes_surjective (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z]
    (hinj : Function.Injective (fun v : BorelCohomologyRing Z ℂ => borelLambda Z ℂ * v)) :
    Function.Surjective (borelGlobalRes Z) := by
  intro w
  induction w using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of i a =>
    obtain ⟨c, hc⟩ := borelStageRes_surjective_of_lambda_injective Z hinj i a
    exact ⟨_, (borelGlobalRes_of Z i c).trans (congrArg _ hc)⟩
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, hc, hd]⟩

/-- The equivariant Poincaré pairing, given by the degree-zero three-point integral with the unit,
is perfect over the polynomial ring of the equivariant parameter. -/
@[blueprint "geometric_borel_pairing_bijective"]
theorem geometricBorelPairing_bijective (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (P : H →ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H),
      (∀ x y : H, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (P x y)) →
      Function.Bijective P := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro P hP
  obtain ⟨N, b, d, -, hd⟩ := borelHomogeneousBasis_of_algebraic_action Y _action
  have hX (v : H) : (Polynomial.X : Polynomial ℂ) • v = borelLambda (ComplexPoint Y.over) ℂ * v := by
    change Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ) Polynomial.X * v = _
    rw [Polynomial.aeval_X]
  have hinj : Function.Injective (fun v : H => borelLambda (ComplexPoint Y.over) ℂ * v) := by
    intro v w hvw
    have h : (Polynomial.X : Polynomial ℂ) • v = (Polynomial.X : Polynomial ℂ) • w :=
      (hX v).trans (hvw.trans (hX w).symm)
    apply b.repr.injective
    ext1 j
    have := congrArg (fun z => b.repr z j) h
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ Polynomial.X_ne_zero this
  refine polynomialPairing_bijective_of_constantTerm b P d (TopologicalSpace.dim Y.over.left) ?_ ?_
  · intro i j r hr
    have h := integral_coeff_eq Y 3 0 ![b i, b j, 1] ![d i, d j, 0] (fun _ => 0) (P (b i) (b j))
      (hP _ _) (by
        intro l k hk
        fin_cases l
        · by_contra hne
          exact hk (hd i k hne)
        · by_contra hne
          exact hk (hd j k hne)
        · by_contra hne
          exact hk (DirectSum.of_eq_of_ne 0 k _ hne)) r hr
    rw [h, Fin.sum_univ_three]
    simp
  · intro h hh
    have hzero : borelGlobalRes (ComplexPoint Y.over) h = 0 := by
      refine (ordinaryPoincarePairing_nondegenerate Y).1 _ fun w => ?_
      obtain ⟨y, rfl⟩ := borelGlobalRes_surjective _ hinj w
      exact (geometricBorelPairing_constantTerm Y h y _ (hP h y)).symm.trans (hh y)
    obtain ⟨v, hv⟩ := exists_smul_X_of_res_eq_zero _ h hzero
    exact ⟨v, hv.trans (hX v).symm⟩

end HodgeAtoms

