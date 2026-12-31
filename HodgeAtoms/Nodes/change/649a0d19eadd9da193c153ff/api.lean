module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
import all HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
import HodgeAtoms.Nodes.change.«44bd4949e9d060d259ce68b3».api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient.api

public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped LaurentPolynomial DirectSum

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- At each degree and bulk monomial the twisted big J-function of the master-space center has only
finitely many powers of the loop variable. -/
theorem masterCenterTwistedBigJ_finite_support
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
    (deg : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (d : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr hcodim).1.structureMap)
    (m : (J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) :
    ∃ S : Finset ℤ, ∀ p ∉ S,
      masterCenterTwistedBigJ X I r hr hcodim gKir φ deg hφ d m p = 0 := by
  unfold masterCenterTwistedBigJ
  refine twistedBigJCoefficient_finite_support _ _ _ _ _ d m fun n => ?_
  obtain ⟨B, hB⟩ := masterCenterTwistedCorrelator_eq_zero_of_large X I r hr hcodim gKir n d
  refine ⟨B, fun a b hb => ?_⟩
  rw [hB b hb]
  rfl

end HodgeAtoms
