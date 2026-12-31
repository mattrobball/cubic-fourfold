module

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import all HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
import all HodgeAtoms.Nodes.change.«44bd4949e9d060d259ce68b3»
import HodgeAtoms.Nodes.«def».iritani.center_substitution.twisted_correlator_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_twisted_j.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The twisted big J-function of the center is the general twisted big J-function, with the correlators
of the inverse-Euler twist normalized by rank factors. -/
theorem masterCenterTwistedBigJ_eq
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over)) n))
    (deg : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hW : (0 : ℤ) ∉ ({-1, 1} : Finset ℤ)) :
    masterCenterTwistedBigJ X I r hr hcodim g φ deg hφ =
      twistedBigJCoefficient
        (φ.map (complexBettiToTauCeti
          (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over))))
        deg (QRR.dualVectors (masterCenterNormalData X I r hr hcodim).1
          (φ.map (complexBettiToTauCeti
            (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr hcodim).1.over)))))
        (gradedBundleEquivariantEulerClass (masterCenterNormalData X I r hr hcodim).1 {-1, 1}
          (masterCenterNormalWeightFamily X I r hr hcodim g))
        (QRR.eulerNormalizationTwistedCorrelator (masterCenterNormalData X I r hr hcodim).1 hW
          (masterCenterNormalWeightFamily X I r hr hcodim g)) := by
  rw [← eulerTwistedCorrelator_eq_eulerNormalizationTwistedCorrelator]
  simp only [QRR.eulerTwistedCorrelator_def]
  rfl

end HodgeAtoms
