module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.lower
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.big_j_repeated
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.master_big_j.api
import Mathlib.Tactic

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

section

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  {J : Type} [Fintype J] [LinearOrder J]

set_option quotPrecheck false
local notation "Centre[" X "," I "," r "," hr "," hc "]" => (masterCenterNormalData X I r hr hc).1
local notation "Primary[" Z "," J "]" =>
  (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z) × ℤ →
    ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
    OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Z)) ℂ)
local notation "Regular[" Z "," J "]" =>
  (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z) × ℤ →
    ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
    Polynomial (OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Z)) ℂ))

variable (φ : Module.Basis J ℂ
    (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Centre[X,I,r,hr,codimension].over)) n))
  (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a)


/-- The normal series preserves the input bound and the vanishing for
repeated odd descendants. -/
theorem masterCenterGaussian_support
    (d : effectiveNumericalCurveClasses Centre[X,I,r,hr,codimension].structureMap)
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) (m : ↥U →₀ ℕ)
    (f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing
      (ComplexPoint Centre[X,I,r,hr,codimension].over) ℂ)))
    (hi : ∀ k p, (f.coeff (-k)).coeff p =
      (masterCenterTwistedBigJ X I r hr codimension g φ degree hφ d
        (m.embDomain (Function.Embedding.subtype _)) (p+1)).coeff k) :
    let o := ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 -
      (m.embDomain (Function.Embedding.subtype _)).sum
        (fun b count => (count : ℤ) * (ofLex (ofLex b).2).2)
    ∀ l : ℤ, l < 0 ∨ (∃ u : ↥U, Odd (degree (ofLex u.1).1 : ℤ) ∧ 1 < m u) →
      (masterCenterQrrNormalSeries X I r hr codimension * f).coeff (l + o) = 0 := by
  intro o l hl
  rcases hl with hn | ⟨u,hu,hmu⟩
  · have ho : (o : WithTop ℤ) ≤ f.orderTop :=
      HahnSeries.le_orderTop_iff_forall.mpr fun k hk =>
        masterCenterGaussian_lower X I r hr codimension g φ degree hφ d U m f hi k
          (WithTop.coe_lt_coe.mp hk)
    have hN : ((0 : ℤ) : WithTop ℤ) ≤
        (masterCenterQrrNormalSeries X I r hr codimension).orderTop := by
      rw [masterCenterQrrNormalSeries_def]
      refine HahnSeries.le_orderTop_iff_forall.mpr fun k hk => ?_
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
      rintro ⟨n,_,rfl⟩
      exact (not_lt.mpr (Int.natCast_nonneg n)) (WithTop.coe_lt_coe.mp hk)
    have ht := (add_le_add hN ho).trans HahnSeries.orderTop_add_le_mul
    rw [WithTop.coe_zero, zero_add] at ht
    exact HahnSeries.le_orderTop_iff_forall.mp ht _ (WithTop.coe_lt_coe.mpr (by simpa using add_lt_add_left hn o))
  · have he : f = 0 := by
      apply HahnSeries.ext
      funext k
      apply LaurentPolynomial.ext
      intro q
      let ι : ↥U ↪ (J ×ₗ (ℕ ×ₗ ℤ)) := Function.Embedding.subtype _
      have hrep : ∃ b, Odd (degree (ofLex b).1 : ℤ) ∧ 1 < m.embDomain ι b := by
        refine ⟨ι u, hu, ?_⟩
        rw [Finsupp.embDomain_apply_self]
        exact hmu
      rw [← neg_neg k, hi, masterCenterTwistedBigJ_eq X I r hr codimension g φ degree hφ
        (by decide), twistedBigJCoefficient_of_repeated _ _ _ _ _ _ _ hrep]
      simp
    rw [he, mul_zero]
    rfl

end
end HodgeAtoms
