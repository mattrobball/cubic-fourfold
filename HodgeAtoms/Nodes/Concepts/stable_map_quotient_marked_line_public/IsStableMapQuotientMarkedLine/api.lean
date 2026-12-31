module

public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
import all HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (CommRingCat.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)

local notation "Htor" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Moduli" => stableMapEquivariantChowStack Y T hT n β ρ
set_option quotPrecheck false in
local notation "MapQuotient" => stackActionQuotient Htor (Moduli).stack (Moduli).action

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding of `IsStableMapQuotientMarkedLine`: the quotiented marked line is given by
witnesses of groupoid-valuedness, the descended labelled forgetful cocone, a slice
inclusion and its slice-extension lift, together with the representing cotangent line on
the prestable-curve stack. -/
theorem isStableMapQuotientMarkedLine_iff (i : Fin n)
    (L : StackFiniteLocallyFreeModule (MapQuotient).X) :
    IsStableMapQuotientMarkedLine Y T hT n β ρ i L ↔
      let S := Spec (CommRingCat.of ℂ)
      letI := degreeStableMapProperty_isClosed Y n β
      let A := degreeStableMapCoherentAction Y T hT n β
      let B := prestableCurveStack n S
      let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
      let P := stackActionQuotientSlicePresentation Htor (Moduli).stack (Moduli).action
      let abs := (Over.forget S).op.toPseudofunctor
      ∃ (hG : IsGroupoidValued (markedCurveStack.{0} n))
        (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
        (hB : (∀ U : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨U⟩)) ∧ B.IsStack (Scheme.fppfTopology.over S))
        (d : P.1 ⟶ B) (j : P.1 ⟶ abs.comp (MapQuotient).X.toSchPseudofunctor)
        (b : (MapQuotient).X.toSchPseudofunctor ⟶ markedCurveStack n)
        (curveLine : StackFiniteLocallyFreeModule (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)),
        IsTorsorQuotientCoconeEvaluation ρ (Moduli).stack (⟨B, hB⟩ : FppfSliceStack S) A c d ∧
        IsSliceInclusion.{1, 0, 0, 1} P.1 j ∧ Nonempty (j ≫ abs.whiskerLeft b ≅ d) ∧
        IsPrestableMarkedCotangentRepresentation i hG hS curveLine ∧
          Nonempty (L.carrier ≅ (stackFiniteLocallyFree_pullback (Z := (MapQuotient).X)
            (Y := ⟨markedCurveStack n, hG, hS⟩) b curveLine).carrier) := by
  unfold IsStableMapQuotientMarkedLine
  exact Iff.rfl

end HodgeAtoms.Stack
