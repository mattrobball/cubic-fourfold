module
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
import all HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public section
open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- The master center Chern-Gaussian series equals its defining
construction: the cohomological center Chern-Gaussian series on the complex
points of the center normal data, at the central Laurent images of the Chern
classes of the dual conormal bundle. -/
theorem masterCenterChernGaussian_def
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (j : Fin (r - 1))
    (f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))) :
    masterCenterChernGaussian X I r hr codimension j f = (by
  let data := masterCenterNormalData X I r hr codimension
  let Y := data.1.over
  let N := data.2.2.2.2.2.2.1
  let F := ComplexPoint Y
  let c := algebraicBundleChernClass Y r N ℂ
  let ch (i : Fin r) : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    ⟨LaurentPolynomial.C (c (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
      algebraicBundleChernLaurentCentral Y r N i⟩
  exact cohomologicalCenterChernGaussian F r hr j ch f) := by
  rfl
end HodgeAtoms
