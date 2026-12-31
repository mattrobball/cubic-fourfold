module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import Mathlib.CategoryTheory.Triangulated.Adjunction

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
/-- The quotient marked line is pulled back from the actual prestable curve.
Its forgetting map descends the labelled cocone on entire torsor groupoids. -/
@[blueprint "stable_map_quotient_marked_line"]
def IsStableMapQuotientMarkedLine (i : Fin n) (L : StackFiniteLocallyFreeModule (MapQuotient).X) : Prop := by
  let S := Spec (CommRingCat.of ℂ)
  letI := private_decl% (degreeStableMapProperty_isClosed Y n β)
  let A := degreeStableMapCoherentAction Y T hT n β
  let B := prestableCurveStack n S
  let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
  let P := stackActionQuotientSlicePresentation Htor (Moduli).stack (Moduli).action
  let abs := (Over.forget S).op.toPseudofunctor
  exact ∃ (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (hB : (∀ U : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨U⟩)) ∧ B.IsStack (Scheme.fppfTopology.over S))
    (d : P.1 ⟶ B) (j : P.1 ⟶ abs.comp (MapQuotient).X.toSchPseudofunctor)
    (b : (MapQuotient).X.toSchPseudofunctor ⟶ markedCurveStack n)
    (curveLine : StackFiniteLocallyFreeModule (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)),
    IsTorsorQuotientCoconeEvaluation ρ (Moduli).stack (⟨B, hB⟩ : FppfSliceStack S) A c d ∧
    IsSliceInclusion.{1, 0, 0, 1} P.1 j ∧ Nonempty (j ≫ abs.whiskerLeft b ≅ d) ∧
    IsPrestableMarkedCotangentRepresentation i hG hS curveLine ∧
      Nonempty (L.carrier ≅ (stackFiniteLocallyFree_pullback (Z := (MapQuotient).X)
        (Y := ⟨markedCurveStack n, hG, hS⟩) b curveLine).carrier)


end HodgeAtoms.Stack
