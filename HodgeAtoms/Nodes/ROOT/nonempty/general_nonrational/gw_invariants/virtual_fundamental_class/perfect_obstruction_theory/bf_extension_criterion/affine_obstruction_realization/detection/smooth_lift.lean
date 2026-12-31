module

import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A compatible presentation of a smooth representable morphism over a scheme
supplies both smoothness over that scheme and a smooth lift of atlases. -/
theorem affineObstruction_smooth_lift
    {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    {f : StackInGroupoids.Hom X (schemeStack U)}
    (A : RelativeDmCotangentPresentation f)
    (hf : IsRepresentableWith (HoldsViaSome @Smooth) f) :
    IsSmoothOver (S := U) ⟨X, f⟩ ∧
      IsSmoothAtlasLift f A.base A.source A.chartMap A.chartComm := by
  constructor
  · let B : StackOver U := ⟨X, f⟩
    refine ⟨A.source, ?_⟩
    have hc := compositionRepresentableSmooth A.source.map f A.source.isSmooth hf
    rw [vcomp_eq_schemeStackMap_atlasStr (B := B) A.source] at hc
    exact schemeMap_smooth_of_isRepresentableSmooth (B.atlasStr A.source) hc
  · obtain ⟨r, ex, es, _, he, hs⟩ := A.etaleCover
    refine (isSmoothAtlasLift_iff _ _ _ _ _).2 ⟨r, ex, es, ?_, ?_, hs⟩
    · apply Iso.ext
      ext b x
      exact HodgeAtoms.schemeStack_hom_subsingleton b _ _
    · refine ⟨he.1, he.2.1, ?_⟩
      intro T t
      obtain ⟨R, hR⟩ := he.2.2 T t
      obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
      exact ⟨R, (holdsViaSome_iff_exists R.toBase).2 ⟨π, by have := hπ; infer_instance⟩⟩

end HodgeAtoms.Stack
