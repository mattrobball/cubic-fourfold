module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.quotient_line_reindex
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.unique
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open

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

/-- The pullback along the mixed map of the marked line at `i` is isomorphic to the marked line at
`σ i`: on the quotient this is the pullback of the quotient marked line at `i` along the map
induced by `t`, which is the quotient marked line at `σ i` by
`IsStableMapQuotientMarkedLine.reindex` and the uniqueness of quotient marked lines; pulled back
and passed to the small étale site, this gives the isomorphism of étale module pullbacks. -/
theorem mixed_marked_line_pullback_iso (σ : Equiv.Perm (Fin n)) (i : Fin n)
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
      ∀ (hM : IsSeparatedDMFiniteType M),
        Nonempty (rationalSectionPullbackTarget R.left hM.1 hM.1 (line i) ≅ line (σ i)) := by
  intro X Htor q M t' R lines line hM
  have hri := IsStableMapQuotientMarkedLine.reindex Y T hT n β ρ σ i t ht
    (lines i).val (lines i).property
  obtain ⟨l₁⟩ := isStableMapQuotientMarkedLine_unique Y T hT n β ρ (σ i) hri
    (lines (σ i)).property
  have hBASE : ∃ θf, StackOver.twoFibreProductBaseChange
        (stackActionQuotientForget Htor X.stack X.action)
        (stackActionQuotientForget Htor X.stack X.action) a.classifying
        (stackActionQuotientMap Htor X.stack X.stack X.action X.action t') θf =
      stackActionMixedQuotientMapAlong Htor X.stack X.action a.classifying X.stack X.action t' :=
    ⟨_, rfl⟩
  obtain ⟨θf, hRabs⟩ := hBASE
  have hcell : @CategoryTheory.Iso
      ((StackOver.twoFibreProduct (stackActionQuotientForget Htor X.stack X.action)
          a.classifying).X.toSchPseudofunctor ⟶
        (stackActionQuotient Htor X.stack X.action).X.toSchPseudofunctor) _
      (((StackOver.twoFibreProductFst (stackActionQuotientForget Htor X.stack X.action)
            a.classifying).left) ≫
        (stackActionQuotientMap Htor X.stack X.stack X.action X.action t').left)
      (((StackOver.twoFibreProductBaseChange
          (stackActionQuotientForget Htor X.stack X.action)
          (stackActionQuotientForget Htor X.stack X.action) a.classifying
          (stackActionQuotientMap Htor X.stack X.stack X.action X.action t') θf).left) ≫
        (StackOver.twoFibreProductFst (stackActionQuotientForget Htor X.stack X.action)
            a.classifying).left) :=
    StackOver.twoFibreProductBaseChangeCell _ _ _ _ θf
  rw [hRabs] at hcell
  rw [← EdidinGrahamStablePair.toQuotient_def] at hcell
  obtain ⟨l₂⟩ := pullback_carrier_iso_of_modification hcell (lines i).val
  obtain ⟨e1⟩ := stackFiniteLocallyFree_toEtale_pullback_iso R.left hM.1 hM.1
    (stackFiniteLocallyFree_pullback (a.toQuotient q).left (lines i).val)
  obtain ⟨e2⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso
    (stackFiniteLocallyFree_pullbackCompIso R.left (a.toQuotient q).left (lines i).val ≪≫ l₂ ≪≫
      (stackFiniteLocallyFree_pullbackCompIso (a.toQuotient q).left
        (stackActionQuotientMap Htor X.stack X.stack X.action X.action t').left
        (lines i).val).symm ≪≫
      stackFiniteLocallyFree_pullbackCarrierIso (a.toQuotient q).left l₁)
  exact ⟨e1 ≪≫ e2⟩

end HodgeAtoms.Stack
