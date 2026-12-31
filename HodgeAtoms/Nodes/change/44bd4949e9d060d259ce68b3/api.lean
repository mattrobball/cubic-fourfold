module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«44bd4949e9d060d259ce68b3»
import all HodgeAtoms.Nodes.change.«44bd4949e9d060d259ce68b3»
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator.api

public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped LaurentPolynomial

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The twisted correlators of the master-space center vanish once the total psi power is large. -/
theorem masterCenterTwistedCorrelator_eq_zero_of_large
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (n : ℕ) (d : effectiveNumericalCurveClasses
      (masterCenterNormalData X I r hr hcodim).1.structureMap) :
    ∃ B : ℤ, ∀ b : Fin n → ℕ, B < ∑ i, (b i : ℤ) →
      masterCenterTwistedCorrelator X I r hr hcodim gKir n b d = 0 := by
  unfold masterCenterTwistedCorrelator
  exact inverseEulerTwistedCorrelator_snd_eq_zero_of_large _ _ _ _ n d

end HodgeAtoms
