module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff».api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.laurent_transpose

public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped LaurentPolynomial DirectSum

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The coefficients of the twisted big J-function of the master-space center, with the constant
power of the loop variable removed, form a family of Laurent series in `1 / λ`. -/
theorem masterCenterTwistedInput_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over)) n))
    (deg : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a) :
    ∃ input : effectiveNumericalCurveClasses
          (masterCenterNormalData X I r hr hcodim).1.structureMap →
        ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) →
        LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing
          (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over) ℂ)),
      ∀ d m k p, ((input d m).coeff (-k)).coeff p =
        (masterCenterTwistedBigJ X I r hr hcodim gKir φ deg hφ d m (p + 1)).coeff k := by
  have h := fun d m => masterCenterTwistedBigJ_finite_support X I r hr hcodim gKir φ deg hφ d m
  choose S hS using h
  have h2 := fun d m => exists_laurent_transpose _ (S d m) (hS d m)
  choose input hinput using h2
  exact ⟨input, hinput⟩

end HodgeAtoms
