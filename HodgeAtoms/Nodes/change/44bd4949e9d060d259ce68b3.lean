module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center_weight_family
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

public noncomputable section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped LaurentPolynomial

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The `(N, e_T⁻¹)`-twisted genus-zero descendant correlators of the fixed center `Z`, for the
equivariant normal bundle `N = N_{Z/W}`: the virtual integrals of `∏ ev_i^*(a_i) ψ_i^{b_i}` against
the class `e_T(Rπ_* f^* N)⁻¹` of `masterCenterTwistingClass`, with values in `ℂ[λ, λ⁻¹]`, for a
numerical class. -/
@[blueprint "change.44bd4949e9d060d259ce68b3"]
def masterCenterTwistedCorrelator
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (n : ℕ) (b : Fin n → ℕ) :
    effectiveNumericalCurveClasses (masterCenterNormalData X I r hr hcodim).1.structureMap →
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over) ℂ) ℂ[T;T⁻¹] :=
  inverseEulerTwistedCorrelator (masterCenterNormalData X I r hr hcodim).1 {-1, 1} (by decide)
    (masterCenterNormalWeightFamily X I r hr hcodim gKir) n b
    |>.2

end HodgeAtoms
