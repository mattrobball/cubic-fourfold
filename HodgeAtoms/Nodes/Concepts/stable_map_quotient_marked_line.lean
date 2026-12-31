module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
import TauCeti.CategoryTheory.Sites.Descent.Over

@[expose] public noncomputable section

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
/-- The classifying curve of the universal family descends along every torsor,
and its marked cotangent lines exist simultaneously on the quotient. -/
@[blueprint "stable_map_quotient_marked_lines_exist"]
theorem stableMapQuotientMarkedLinesExist : ∃ L : Fin n → StackFiniteLocallyFreeModule (MapQuotient).X,
    ∀ i, IsStableMapQuotientMarkedLine Y T hT n β ρ i (L i) := by
  let S := Spec (CommRingCat.of ℂ)
  have hClosure : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  let A := degreeStableMapCoherentAction Y T hT n β
  let B := prestableCurveStack n S
  let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
  let P := stackActionQuotientSlicePresentation Htor (Moduli).stack (Moduli).action
  let abs := (Over.forget S).op.toPseudofunctor
  have hAff : IsAffineHom (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X.hom :=
    splitTorus_isAffineHom (K := ℂ) r
  have hFlat : Flat (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X.hom :=
    splitTorus_flat (K := ℂ) r
  have hLFP : LocallyOfFinitePresentation
      (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X.hom :=
    splitTorus_locallyOfFinitePresentation (K := ℂ) r
  have hG : IsGroupoidValued (markedCurveStack.{0} n) :=
    (universalPrestableCurve.{0} n).data.base_isGroupoid
  have hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology := markedCurveStack_isStack n
  have hB : (∀ U : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨U⟩)) ∧
      B.IsStack (Scheme.fppfTopology.over S) := by
    refine ⟨fun U => ?_, ?_⟩
    · exact (universalPrestableCurve.{0} n).data.base_isGroupoid U.unop.left
    · have hStackInst := markedCurveStack_isStack.{0} n
      show ((markedCurveStack.{0} n).over S).IsStack (Scheme.fppfTopology.over S)
      infer_instance
  obtain ⟨d, hd⟩ := torsorQuotientCoconeDescent ρ (Moduli).stack ⟨B, hB⟩ A c
  obtain ⟨j, hj⟩ := exists_isSliceInclusion P.1
  obtain ⟨b, hb⟩ := exists_extension_of_sliceInclusion (V := markedCurveStack.{0} n)
    (F := P.1) (fun U => hG U.unop) hj d
  have step : ∀ i : Fin n, ∃ L : StackFiniteLocallyFreeModule (MapQuotient).X,
      IsStableMapQuotientMarkedLine Y T hT n β ρ i L := by
    intro i
    obtain ⟨curveLine, hcl, -⟩ := prestableMarkedCotangentBundle (n := n) i hG hS
    refine ⟨stackFiniteLocallyFree_pullback (Z := (MapQuotient).X)
      (Y := ⟨markedCurveStack n, hG, hS⟩) b curveLine, ?_⟩
    rw [isStableMapQuotientMarkedLine_iff]
    exact ⟨hG, hS, hB, d, j, b, curveLine, hd, hj, hb, hcl, ⟨Iso.refl _⟩⟩
  exact ⟨fun i => (step i).choose, fun i => (step i).choose_spec⟩

end HodgeAtoms.Stack
