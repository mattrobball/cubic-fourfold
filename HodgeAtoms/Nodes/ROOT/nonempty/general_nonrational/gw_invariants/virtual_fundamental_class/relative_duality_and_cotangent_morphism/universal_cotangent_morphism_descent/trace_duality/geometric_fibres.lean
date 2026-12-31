module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- A geometric point lifts to a nodal chart by a closed point of its étale base.
Pulling back the chart along this lift gives a prestable scheme fibre. -/
theorem hasPrestableGeometricFibres_of_affineNodalCharts
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hc : hasAffineNodalSchemeCharts f) : HasPrestableGeometricFibres f := by
  apply hasPrestableGeometricFibres_of_forall
  intro K _ _ t
  obtain ⟨U, r, -, hr, ⟨y, -⟩, ⟨e⟩⟩ :=
    (hasAffineNodalSchemeCharts_iff f).mp hc _ t (IsLocalRing.closedPoint K)
  let : CompactSpace U.base := U.baseCompact
  let : Nonempty U.base := ⟨y⟩
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := U.base)).exists_closed_singleton Set.univ_nonempty
  let s := pointOfClosedPoint r x hx
  have hs : (schemeStackMap s).vcomp (schemeStackMap r) =
      Pseudofunctor.StrongTrans.id (schemeStack (Spec (.of K))).toSchPseudofunctor := by
    rw [← schemeStackMap_comp_eq, show s ≫ r = 𝟙 _ from pointOfClosedPoint_comp r x hx,
      schemeStackMap_id_eq]
  have hcart : IsTwoCartesian U.toCurve (schemeStackMap U.family) f U.toBase :=
    ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
  have hpb := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback U.family s)
  have hp := isTwoCartesian_paste_left hcart hpb rfl rfl
  have retract {A B C : SchPseudofunctor.{u}} (i : A ⟶ B) (p : B ⟶ A)
      (a : A ⟶ C) (b : B ⟶ C) (h : i ≫ p = 𝟙 A) (c : p ≫ a ≅ b) :
      i ≫ b ≅ a :=
    Bicategory.whiskerLeftIso i c.symm ≪≫ (α_ i p a).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso h) a ≪≫ (λ_ a)
  let b := retract (schemeStackMap s) (schemeStackMap r) t U.toBase hs e
  obtain ⟨Q, ha, hf, hg⟩ := isTwoCartesian_of_iso_bottom b hp
  let : PrestableFamily U.family := U.prestable
  exact ⟨pullback U.family s, (schemeStackMap (pullback.fst U.family s)).vcomp U.toCurve,
    pullback.snd U.family s, TwoCartesianSquareAt.mk Q ha hf hg, inferInstance⟩

end HodgeAtoms
