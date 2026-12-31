module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.change.geometric_borel_zero_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public section

open AlgebraicGeometry CategoryTheory
open scoped MonObj
namespace HodgeAtoms

theorem bigJFixed_three_expansion {H : Type*} [Ring H] [Module (Polynomial ℂ) H]
    {N : ℕ} (b : Module.Basis (Fin N) (Polynomial ℂ) H)
    (P : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (C : Bool → (Fin 3 → Fin N) → LaurentPolynomial ℂ)
    (hm : ∀ u v : H, P u v = P (u * v) 1)
    (hc : ∀ i j k : Fin N, Polynomial.toLaurent (P (b i * b j) (b k)) =
      C false ![i,j,k] + C true ![i,j,k]) (x y : H) :
    Polynomial.toLaurent (P x y) =
      ∑ i, ∑ j, ∑ k, Polynomial.toLaurent (b.repr x i * b.repr y j * b.repr 1 k) *
        (C false ![i,j,k] + C true ![i,j,k]) := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, map_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hm (b i) (b j), mul_left_comm]
  conv_lhs => rw [← b.sum_repr (1 : H)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, map_mul, hc, mul_assoc]

/-- Extend the two scalar localization tables on triples of basis classes to the
geometric pairing. The third input is expanded even when the basis omits the unit. -/
theorem bigJFixed_three_point (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {N : ℕ} :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) H)
      (P : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (_hP : ∀ x y : H, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (P x y))
      (C : Bool → (Fin 3 → Fin N) → LaurentPolynomial ℂ)
      (_hC : ∀ idx : Fin 3 → Fin N, ∃ p : Polynomial ℂ,
        IsGeometricBorelDescendantValue Y 3 0 (fun l => b (idx l)) (fun _ => 0) p ∧
        Polynomial.toLaurent p = C false idx + C true idx)
      (x y : H),
    Polynomial.toLaurent (P x y) =
      ∑ i, ∑ j, ∑ k, Polynomial.toLaurent (b.repr x i * b.repr y j * b.repr 1 k) *
        (C false ![i,j,k] + C true ![i,j,k]) := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b P hP C hC x y
  have hm (u v : H) : P u v = P (u * v) 1 := by
    refine geometricBorelDescendantValue_unique Y borelLambda_aeval_punit_injective 3 0 _ _ _ _
      (hP u v) (IsGeometricBorelDescendantValue.zero_product Y (n := 2) _ _ _ _ (hP (u*v) 1) ?_)
    simp [List.ofFn_succ]
  have hc (i j k : Fin N) : Polynomial.toLaurent (P (b i * b j) (b k)) =
      C false ![i,j,k] + C true ![i,j,k] := by
    obtain ⟨v, hv, hv'⟩ := hC ![i,j,k]
    refine Eq.trans (congrArg Polynomial.toLaurent ?_) hv'
    refine geometricBorelDescendantValue_unique Y borelLambda_aeval_punit_injective 3 0 _ _ _ _
      (hP _ _) (IsGeometricBorelDescendantValue.zero_product Y (n := 2) _ _ _ _ hv ?_)
    simp [List.ofFn_succ, mul_assoc]
  exact bigJFixed_three_expansion b P C hm hc x y

end HodgeAtoms
