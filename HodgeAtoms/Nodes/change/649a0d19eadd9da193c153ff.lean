module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«44bd4949e9d060d259ce68b3»
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Order.PSigma

public noncomputable section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped LaurentPolynomial DirectSum

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The inverse-Euler-twisted genus-zero big J-function of the fixed center `Z`, for the equivariant
normal bundle `N = N_{Z/W}`:
`J(t) = z + t(z) + ∑ (Q^d / n!) (φ^i ∪ e_T(N)) ⟨t(-ψ), …, t(-ψ), φ_i / (z - ψ)⟩_{0,n+1,d}`,
as the family of its coefficients in `H^*(Z)[λ, λ⁻¹]` at an effective numerical class `d`, a
monomial in the formal coordinates `t_n^{i,k}` of `t(z) = ∑ t_n^{i,k} φ_i λ^k z^n`, and an integer
exponent of `z`. Here `φ` is a homogeneous basis of `H^*(Z)` with Poincaré dual classes `φ^i`
(`∫ φ_j ∪ φ^i = δ_{ij}`), and `1 / c(N) = e_T(N)` is the equivariant Euler class. -/
@[blueprint "change.649a0d19eadd9da193c153ff"]
def masterCenterTwistedBigJ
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
    (deg : J → ℕ) (_hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a) :
    effectiveNumericalCurveClasses (masterCenterNormalData X I r hr hcodim).1.structureMap →
      ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) → ℤ →
      (OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over) ℂ)[T;T⁻¹] :=
  twistedBigJCoefficient
    (fun i => complexBettiToTauCeti
      (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over)) (φ i))
    deg (QRR.dualVectors (masterCenterNormalData X I r hr hcodim).1
      (φ.map (complexBettiToTauCeti
        (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over)))))
    (gradedBundleEquivariantEulerClass (masterCenterNormalData X I r hr hcodim).1 {-1, 1}
      (masterCenterNormalWeightFamily X I r hr hcodim gKir))
    (fun n d a b => masterCenterTwistedCorrelator X I r hr hcodim gKir n b d a)

end HodgeAtoms
