module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.algebraic_bundle_chern_laurent_central
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import Mathlib.CategoryTheory.DifferentialObject

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The normalized stationary coefficient on the actual center of the
blowup, evaluated at all Chern classes of the dual conormal bundle. -/
@[blueprint "master_center_chern_gaussian"]
def masterCenterChernGaussian (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (j : Fin (r - 1)) :=
  let data := masterCenterNormalData X I r hr codimension
  let Y := data.1.over
  let N := data.2.2.2.2.2.2.1
  let F := ComplexPoint Y
  let c := algebraicBundleChernClass Y r N ℂ
  let ch (i : Fin r) : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    ⟨LaurentPolynomial.C (c (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
      algebraicBundleChernLaurentCentral Y r N i⟩
  cohomologicalCenterChernGaussian F r hr j ch

end HodgeAtoms
