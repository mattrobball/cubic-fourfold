module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.Smooth.ExceptionalDivisor

public section

open AlgebraicGeometry CategoryTheory

universe u

/-- For a smooth connected integral projective scheme `X` over `ℂ`, and a smooth connected
closed center `V(I)` of actual codimension `r ≥ 2`, the exceptional ideal of the HodgeAtoms
blow-up is an effective Cartier ideal and its exceptional subscheme is smooth over `ℂ`.

Here `n` and `n - r` are the relative dimensions of `X` and `V(I)`, so `r` is the codimension.
The project blow-up datum is the relative Proj of the Rees algebra and packages the exceptional
subscheme as the scheme-theoretic inverse image `X̃ ×_X V(I)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.cartier_and_smooth"]
theorem HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.cartier_and_smooth
    {X : Scheme.{0}} (fX : X ⟶ Spec (.of ℂ)) (n r : ℕ)
    [IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [AlgebraicGeometry.IsGrothendieckProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (_hr : 2 ≤ r) (hrn : r ≤ n) (_hproper : I ≠ ⊥) :
    let exceptional := I.exceptionalDivisor
    exceptional.IsEffectiveCartierIdeal ∧
      Smooth (exceptional.subschemeι ≫ I.blowUpπ ≫ fX) := by
  dsimp
  constructor
  · change (I.comap (Scheme.IdealSheafData.blowUpπ I)).IsEffectiveCartierIdeal
    rw [Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible]
    exact Scheme.IdealSheafData.blowUp.isInvertible_comap_π I
  · change Smooth
      ((I.comap (Scheme.IdealSheafData.blowUpπ I)).subschemeι ≫
        Scheme.IdealSheafData.blowUpπ I ≫ fX)
    exact AlgebraicGeometry.smooth_exceptional fX n r I hrn
