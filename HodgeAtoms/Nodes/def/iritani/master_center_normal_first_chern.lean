module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.first

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A constant Laurent polynomial with commuting coefficient is central. -/
theorem laurentPolynomial_C_mem_center {R : Type} [Ring R] [Algebra ℂ R] (a : R)
    (h : ∀ x : R, Commute x a) :
    LaurentPolynomial.C a ∈ Subalgebra.center ℂ (LaurentPolynomial R) := by
  refine Subalgebra.mem_center_iff.mpr fun f => ?_
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, mul_add, hp, hq]
  | C_mul_T n b =>
    rw [mul_assoc, LaurentPolynomial.T_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      (h b).eq]

/-- The normal first Chern class recorded in the center data is the first Chern class of the normal
bundle used by the center Gaussian. -/
@[blueprint "master_center_normal_first_chern"]
theorem masterCenterNormalData_rho_eq
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    let data := masterCenterNormalData X I r hr codimension
    algebraicBundleChernClass data.1.over r data.2.2.2.2.2.2.1 ℂ
        ((⟨0, by omega⟩ : Fin r).succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)) =
      DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint data.1.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2 data.2.2.2.2.2.2.2.2.2.2.2.2 := by
  let data := masterCenterNormalData X I r hr codimension
  haveI : SmoothOfRelativeDimension data.2.2.1 data.1.over.hom := data.2.2.2.1
  haveI : T2Space (ComplexPoint data.1.over) := data.2.2.2.2.2.2.2.2.1
  haveI : SecondCountableTopology (ComplexPoint data.1.over) := data.2.2.2.2.2.2.2.2.2.1
  exact algebraicBundleChernClass_one data.1.over data.2.2.1 r data.2.2.2.2.2.2.1 _ rfl

end HodgeAtoms
