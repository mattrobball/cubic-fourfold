module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.cotangent_reindex
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.quotient_intertwine
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Base" => Spec (CommRingCat.of ℂ)
variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over Base)) (hT : IsSplitTorusOver T)
  [ModObj T.X Y.over] (n : ℕ)
  (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
  {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)

/-- Pulling a quotient marked line at `i` back along the relabelling by `σ` gives a quotient marked line
at `σ i`. -/
theorem IsStableMapQuotientMarkedLine.reindex (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (t : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapCoherentAction Y T hT n β).action ⟶
        (degreeStableMapCoherentAction Y T hT n β).action)
    (ht : letI := degreeStableMapProperty_isClosed Y n β
      let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
      Nonempty (t ≫ c ≅ c ≫ (CategoryTheory.Grothendieck.forget
        (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.whiskerLeft
          ((Over.forget Base).op.toPseudofunctor.whiskerLeft
            (markedCurveStackReindex.{0} n σ)))) :
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let Htor := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let M := stackActionQuotient Htor X.stack X.action
    letI := degreeStableMapProperty_isClosed Y n β
    let t' : X.action.action ⟶ X.action.action :=
      CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := degreeStableMapCoherentAction Y T hT n β)
        (A' := degreeStableMapCoherentAction Y T hT n β) t
    ∀ L : StackFiniteLocallyFreeModule M.X,
      IsStableMapQuotientMarkedLine Y T hT n β ρ i L →
      IsStableMapQuotientMarkedLine Y T hT n β ρ (σ i)
        (stackFiniteLocallyFree_pullback (Z := M.X) (Y := M.X)
          (stackActionQuotientMap Htor X.stack X.stack X.action X.action t').left L) := by
  intro X Htor M t' L hL
  have hAff : IsAffineHom Htor.X.hom := splitTorus_isAffineHom (K := ℂ) r
  have hFlat : Flat Htor.X.hom := splitTorus_flat (K := ℂ) r
  have hLFP : LocallyOfFinitePresentation Htor.X.hom :=
    splitTorus_locallyOfFinitePresentation (K := ℂ) r
  obtain ⟨hG, hS, hB, d, j, b, C, hev, hj, ⟨e⟩, hrep, ⟨l⟩⟩ :=
    (isStableMapQuotientMarkedLine_iff Y T hT n β ρ i L).mp hL
  refine (isStableMapQuotientMarkedLine_iff Y T hT n β ρ (σ i) _).mpr
    ⟨hG, hS, hB, d, j, b, _, hev, hj, ⟨e⟩, hrep.reindex hG hS σ i C, ?_⟩
  have h₂ := hev.exists_iso_of_intertwines t _ ht
  obtain ⟨q⟩ := exists_iso_sliceExtensionMap_comp hj _ b (markedCurveStackReindex.{0} n σ) d ⟨e⟩ h₂
  have hleft : (stackActionQuotientMap Htor X.stack X.stack X.action X.action t').left =
      sliceExtensionMap (stackActionQuotientSliceMap Htor X.stack X.stack X.action X.action t') :=
    StackOver.ofSliceMap_left _ _ _ _ _
  rw [hleft]
  obtain ⟨m⟩ := pullback_carrier_iso_of_modification (X := M.X)
    (Y := ⟨markedCurveStack n, hG, hS⟩) q C
  exact ⟨stackFiniteLocallyFree_pullbackCarrierIso (W := M.X) (Z := M.X) _ l ≪≫
    stackFiniteLocallyFree_pullbackCompIso (W := M.X) (Z := M.X)
      (Y := ⟨markedCurveStack n, hG, hS⟩) _ b C ≪≫ m.symm ≪≫
    (stackFiniteLocallyFree_pullbackCompIso (W := M.X) (Z := ⟨markedCurveStack n, hG, hS⟩)
      (Y := ⟨markedCurveStack n, hG, hS⟩) b (markedCurveStackReindex.{0} n σ) C).symm⟩

end HodgeAtoms.Stack
