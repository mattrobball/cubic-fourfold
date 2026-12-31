module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_point_range
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- Detect membership in a scheme pullback by the image of the corresponding stack point. -/
theorem qrrCoverNodeRange {S C : StackInGroupoids.{0}} {Z X : Scheme.{0}}
    {u : StackInGroupoids.Hom (schemeStack Z) S} {j : Z ⟶ X}
    {d : StackInGroupoids.Hom S C} {a : StackInGroupoids.Hom (schemeStack X) C}
    (sq : IsTwoCartesian u (schemeStackMap j) d a) (x : X) :
    stackPointsMap a (StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor) x) ∈
        Set.range (stackPointsMap d) ↔ x ∈ Set.range j := by
  rw [stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _ (isTwoCartesian_swap sq),
    range_stackPointsMap_schemeStackMap]
  constructor
  · rintro ⟨y, hy, he⟩
    exact (isHomeomorph_stackPointsOfScheme_id X).injective he ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

end HodgeAtoms
