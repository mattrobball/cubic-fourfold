module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_point_range
public import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp

import HodgeAtoms.Nodes.«def».chow.transverse_gysin.open_part
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- A common Cartesian pullback on the auxiliary charts is saturated
over the point space of the stack. -/
theorem regularSpecialization_chartSaturation {X N : StackInGroupoids.{0}}
    {T V U : Scheme.{0}} (t : T ⟶ V) (q : V ⟶ U)
    (τ : StackInGroupoids.Hom (schemeStack U) N)
    (a : StackInGroupoids.Hom (schemeStack T) X) (p : StackInGroupoids.Hom X N)
    (sq : IsTwoCartesian a (schemeStackMap t) p ((schemeStackMap q).vcomp τ)) (x : V) :
    x ∈ Set.range t ↔ StackPoints.ofScheme τ (q x) ∈ Set.range (stackPointsMap p) := by
  let e := Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor
  have h := stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _
    (isTwoCartesian_swap sq) (StackPoints.ofScheme e x)
  have he : stackPointsMap ((schemeStackMap q).vcomp τ) (StackPoints.ofScheme e x) =
      StackPoints.ofScheme τ (q x) :=
    by
      refine (stackPointsMap_ofScheme_id ((schemeStackMap q).vcomp τ) x).trans ?_
      rw [schemeStackMap_def]
      exact StackPoints.ofScheme_precomp τ q x
  rw [he, range_stackPointsMap_schemeStackMap] at h
  refine Iff.trans ?_ h.symm
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, heq⟩
    exact (isHomeomorph_stackPointsOfScheme_id V).injective heq ▸ hy

end HodgeAtoms.Stack
