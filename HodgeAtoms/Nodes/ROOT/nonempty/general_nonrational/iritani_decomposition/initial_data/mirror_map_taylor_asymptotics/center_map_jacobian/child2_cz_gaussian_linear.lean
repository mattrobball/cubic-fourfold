module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.linear

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The center Chern-Gaussian coefficient map is complex-linear in the input series:
for a finitely supported family of complex polynomials, the combination of the
coefficients of the Gaussians equals the coefficient of the Gaussian of the same
combination of inputs. Route: the Gaussian is evaluated in a square-zero extension
of the center by the coefficient ring, so addition and complex scalars pass inside;
HahnSeries and LaurentPolynomial coefficient maps are linear. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_cz_gaussian_linear"]
theorem masterCenterChernGaussian_coeff_finsuppSum
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (N : ℕ) (j : Fin (r - 1)) (k z : ℤ)
    (w : Fin N →₀ Polynomial ℂ)
    (s : Fin N → ℕ →
      LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))) :
    (w.sum fun i p => p.sum fun n a =>
      a • ((masterCenterChernGaussian X I r hr codimension j (s i n)).coeff k).coeff z) =
      ((masterCenterChernGaussian X I r hr codimension j
        (w.sum fun i p => p.sum fun n a => a • s i n)).coeff k).coeff z := by
  -- Square-zero evaluation: G is additive and ℂ-linear; then Finsupp/Polynomial sums
  -- of a linear map equal the map of the sum. See sketch.
  let A := LaurentPolynomial (OrdinaryCohomologyRing
    (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)
  let G : LaurentSeries A → OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ :=
    fun t => ((masterCenterChernGaussian X I r hr codimension j t).coeff k).coeff z
  have G_add (t₁ t₂ : LaurentSeries A) : G (t₁ + t₂) = G t₁ + G t₂ := by
    dsimp only [G]
    simp only [masterCenterChernGaussian_def,
      (cohomologicalCenterChernGaussian_linear _ r hr j _).1,
      HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have G_smul (a : ℂ) (t : LaurentSeries A) : G (a • t) = a • G t := by
    dsimp only [G]
    simp only [masterCenterChernGaussian_def,
      (cohomologicalCenterChernGaussian_linear _ r hr j _).2,
      HahnSeries.coeff_smul, AddMonoidAlgebra.coeff_smul_apply]
  have G_zero : G 0 = 0 := by
    simpa using G_smul (0 : ℂ) 0
  let L : LaurentSeries A →+ OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ :=
    { toFun := G, map_zero' := G_zero, map_add' := G_add }
  have G_sum_poly (p : Polynomial ℂ) (t : ℕ → LaurentSeries A) :
      G (p.sum fun n a => a • t n) = p.sum fun n a => a • G (t n) := by
    change L (p.sum fun n a => a • t n) = _
    simp only [Polynomial.sum_def, map_sum]
    change (∑ n ∈ p.support, G (p.coeff n • t n)) = _
    simp only [G_smul]
  change (w.sum fun i p => p.sum fun n a => a • G (s i n)) =
    G (w.sum fun i p => p.sum fun n a => a • s i n)
  have hsum :
      G (w.sum fun i p => p.sum fun n a => a • s i n) =
        w.sum fun i p => p.sum fun n a => a • G (s i n) := by
    change L (w.sum fun i p => p.sum fun n a => a • s i n) = _
    simp only [Finsupp.sum, map_sum]
    change (∑ i ∈ w.support, G ((w i).sum fun n a => a • s i n)) = _
    simp only [G_sum_poly]
  exact hsum.symm

end HodgeAtoms
