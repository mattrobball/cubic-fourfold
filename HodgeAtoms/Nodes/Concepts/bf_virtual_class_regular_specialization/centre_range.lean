module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_point_range
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.open_part
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_cover_dimension

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Read the inverse image of the centre on scheme points. -/
theorem regularSpecialization_centreRange {X Y : StackInGroupoids.{0}}
    {U T : Scheme.{0}} (k : U ⟶ T)
    {j : StackInGroupoids.Hom (schemeStack U) X}
    {t : StackInGroupoids.Hom (schemeStack T) Y} {i : StackInGroupoids.Hom X Y}
    (sq : IsTwoCartesian j (schemeStackMap k) i t) (x : T) :
    StackPoints.ofScheme t x ∈ Set.range (stackPointsMap i) ↔ x ∈ Set.range k := by
  rw [← stackPointsMap_ofScheme_id]
  refine Iff.trans (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _
    (isTwoCartesian_swap sq) _) ?_
  have eq (y : U) : stackPointsMap (schemeStackMap k)
      (StackPoints.ofScheme (𝟙 (schemeStack U).toSchPseudofunctor) y) =
      StackPoints.ofScheme (𝟙 (schemeStack T).toSchPseudofunctor) (k y) := by
    rw [schemeStackMap_def]
    exact stackPointsMap_ofPresheaf_ofScheme_id_public k y
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := (isHomeomorph_stackPointsOfScheme_id U).surjective z
    exact ⟨y, (isHomeomorph_stackPointsOfScheme_id T).injective ((eq y).symm.trans hz)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, eq y⟩

end HodgeAtoms.Stack
