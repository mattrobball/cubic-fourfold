module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.cartier_classifier
import all HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.cartier_classifier

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (CommRingCat.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)

/-- A mixed curve classifier is a torsor cocone evaluation classified by the labelled
curve forgetting, with a slice inclusion and a cell identifying the descended map. -/
theorem isMixedCurveClassifier_iff
    [ (degreeStableMapProperty Y n β).IsClosedUnderMapObj ]
    (b : (stackActionQuotient (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
      (stableMapEquivariantChowStack Y T hT n β ρ).stack
      (stableMapEquivariantChowStack Y T hT n β ρ).action).X.toSchPseudofunctor ⟶
        markedCurveStack n) :
    IsMixedCurveClassifier Y T hT n β ρ b ↔
      ∃ (hB : (∀ U : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ,
            IsGroupoid ((prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj ⟨U⟩)) ∧
          (prestableCurveStack n (Spec (CommRingCat.of ℂ))).IsStack
            (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))))
        (d : (stackActionQuotientSlicePresentation
            (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
            (stableMapEquivariantChowStack Y T hT n β ρ).stack
            (stableMapEquivariantChowStack Y T hT n β ρ).action).1 ⟶
          prestableCurveStack n (Spec (CommRingCat.of ℂ)))
        (j : (stackActionQuotientSlicePresentation
            (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
            (stableMapEquivariantChowStack Y T hT n β ρ).stack
            (stableMapEquivariantChowStack Y T hT n β ρ).action).1 ⟶
          (Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor.comp
            (stackActionQuotient (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
              (stableMapEquivariantChowStack Y T hT n β ρ).stack
              (stableMapEquivariantChowStack Y T hT n β ρ).action).X.toSchPseudofunctor),
        IsTorsorQuotientCoconeEvaluation ρ
          (stableMapEquivariantChowStack Y T hT n β ρ).stack
          ⟨prestableCurveStack n (Spec (CommRingCat.of ℂ)), hB⟩
          (degreeStableMapCoherentAction Y T hT n β)
          (stableMapLabelledCurveForgetting Y T hT n β).choose d ∧
          IsSliceInclusion.{1, 0, 0, 1}
            (stackActionQuotientSlicePresentation
              (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
              (stableMapEquivariantChowStack Y T hT n β ρ).stack
              (stableMapEquivariantChowStack Y T hT n β ρ).action).1 j ∧
          Nonempty (j ≫ (Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor.whiskerLeft b ≅ d) :=
  Iff.rfl

end HodgeAtoms
