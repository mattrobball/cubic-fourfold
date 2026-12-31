module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.mixed_pullback_iso
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.quotient_line_reindex
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.unique
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.proper_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Base" => Spec (CommRingCat.of ℂ)
variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over Base)) (hT : IsSplitTorusOver T)
  [ModObj T.X Y.over] (n : ℕ)
  (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
  {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)

/-- On the mixed stack of a stable pair, pushing forward along the relabelling by `σ` turns the first
Chern operation of the marked line at `σ i` into the one at `i`. -/
theorem mixed_marked_line_reindex (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (t : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapCoherentAction Y T hT n β).action ⟶
        (degreeStableMapCoherentAction Y T hT n β).action)
    (ht : letI := degreeStableMapProperty_isClosed Y n β
      let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
      Nonempty (t ≫ c ≅ c ≫ (CategoryTheory.Grothendieck.forget
        (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.whiskerLeft
          ((Over.forget Base).op.toPseudofunctor.whiskerLeft
            (markedCurveStackReindex.{0} n σ))))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d) :
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let Htor := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let q := stackActionQuotientForget Htor X.stack X.action
    let M := a.mixed q
    letI := degreeStableMapProperty_isClosed Y n β
    let t' : X.action.action ⟶ X.action.action :=
      CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := degreeStableMapCoherentAction Y T hT n β)
        (A' := degreeStableMapCoherentAction Y T hT n β) t
    let R : StackOver.Hom M M :=
      stackActionMixedQuotientMapAlong Htor X.stack X.action a.classifying X.stack X.action t'
    ∀ (lines : ∀ i : Fin n, {L : StackFiniteLocallyFreeModule
        (stackActionQuotient Htor X.stack X.action).X //
          IsStableMapQuotientMarkedLine Y T hT n β ρ i L}),
      let line (i : Fin n) := stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback (a.toQuotient q).left (lines i).val)
      ∀ (hM : IsSeparatedDMFiniteType M) (hR : IsProperMorphismDMStacks hM hM R)
        (inv : ∀ i, TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf M.X.toSchPseudofunctor) (line i))
        (m : ℤ) (z : rationalChowGroup M.X m),
        chowProperPushforward ℂ (m - 1) hM hM R hR
            (@firstChernChowOperation _ _ M hM (line (σ i)) (inv (σ i)) m z) =
          @firstChernChowOperation _ _ M hM (line i) (inv i) m
            (chowProperPushforward ℂ m hM hM R hR z) := by
  intro X Htor q M t' R lines line hM hR inv m z
  obtain ⟨e⟩ := mixed_marked_line_pullback_iso Y T hT n β ρ σ i t ht a lines hM
  have hIri := isInvertible_rationalSectionPullbackTarget R.left hM.1 hM.1 (line i) (inv i)
  have hiso := @firstChernChowOperation_iso ℂ _ M hM
    (rationalSectionPullbackTarget R.left hM.1 hM.1 (line i)) (line (σ i))
    hIri (inv (σ i)) e m
  have hpush := @firstChernChowOperation_proper_pushforward ℂ _ M hM (line i) (inv i) m
    M hM R hR z
  exact (congrArg (fun f => chowProperPushforward ℂ (m - 1) hM hM R hR (f z))
    hiso).symm.trans hpush

end HodgeAtoms.Stack
