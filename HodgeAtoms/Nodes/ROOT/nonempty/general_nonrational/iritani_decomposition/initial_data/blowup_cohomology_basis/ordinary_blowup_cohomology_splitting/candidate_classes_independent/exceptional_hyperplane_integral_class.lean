module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import Mathlib.Algebra.GroupWithZero.Action.Regular

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Integral first Chern class of the exceptional hyperplane bundle `O_D(1)`.

`D` is the exceptional divisor of the blow-up of a smooth complex scheme `X` of
relative dimension `n` along a smooth center of relative dimension `n - r`, where
`n` and `r` are natural numbers with `r ≤ n`. Assume that `D(ℂ)`, with its analytic
topology, is Hausdorff and second-countable.
The exceptional ideal is effective Cartier, its ideal sheaf is `O(-D)`, and the
dual is `O(D)`. Pulling `O(D)` back along `D ↪ X̃` and dualizing gives `O_D(1)`.
Its integral first Chern class in `H²(D(ℂ); ℤ)` is extracted here so that both the
complex-coefficient image and the rational-coefficient image can be formed at their
respective call sites. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.exceptional_hyperplane_integral_class"]
def exceptionalHyperplaneIntegralClass
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [SmoothOfRelativeDimension n fX] (I : X.IdealSheafData)
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)] (hrn : r ≤ n)
    (hT2 : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSC : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))) :
    AlgebraicTopology.Singular.Cohomology ℤ
      (TopCat.of (ComplexPoint
        (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))) 2 :=
  let YD : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
  let E := I.exceptionalDivisor
  have hInv : E.IsInvertible := Scheme.IdealSheafData.blowUp.isInvertible_comap_π I
  have hCart : E.IsEffectiveCartier :=
    (E.isEffectiveCartier_iff).2 (fun x => by
      obtain ⟨U, hxU, g, hg, hspan⟩ := hInv x
      refine ⟨U, hxU, g, ?_, hspan⟩
      rw [isSMulRegular_iff_right_eq_zero_of_smul]
      intro y hy
      exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
  let O1 := cartierDivisorRestrictedBundle E hCart
  have : SmoothOfRelativeDimension (n - 1) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  have : T2Space (ComplexPoint YD) := hT2
  have : SecondCountableTopology (ComplexPoint YD) := hSC
  algebraicLineBundleFirstChernClass YD (n - 1) O1

end HodgeAtoms
