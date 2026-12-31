module

public import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.scheme_maps_module
import all HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.scheme_maps_module
import all HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The test-point pullback of a module built from a compatible family of scheme maps is the
pullback of the sheaf along the map of the test point. -/
theorem stackFiniteLocallyFree_ofSchemeMaps_pullback_eq {Z : StackInGroupoids.{u}} {B : Scheme.{u}}
    (L : FiniteLocallyFreeSheaf B)
    (c : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hc : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y')
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    (stackFiniteLocallyFree_ofSchemeMaps L c hc).pullback y =
      (FiniteLocallyFreeSheaf.pullback (c y)).obj L := by
  rfl

/-- The module on a stack obtained by pulling one finite locally free sheaf on a scheme back
along a compatible family of scheme maps is the module assembled from the family by the
transitivity isomorphisms of the pullbacks. -/
theorem stackFiniteLocallyFree_ofSchemeMaps_eq_ofTrans {Z : StackInGroupoids.{u}} {B : Scheme.{u}}
    (L : FiniteLocallyFreeSheaf B)
    (c : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hc : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      f.base ≫ c y = c y') :
    stackFiniteLocallyFree_ofSchemeMaps L c hc =
      stackFiniteLocallyFree_ofTrans
        (fun y => (FiniteLocallyFreeSheaf.pullback (c y)).obj L)
        (fun {y' y} f => schemeMapsTrans L f.base (c y) (c y') (hc f))
        (fun y => schemeMapsTrans_id L (c y) (hc (𝟙 y)))
        (fun {_ _ _} f g => schemeMapsTrans_comp L f.base g.base _ _ _ (hc g) (hc f)
          (hc (f ≫ g))) := by
  dsimp only [stackFiniteLocallyFree_ofSchemeMaps]

end HodgeAtoms.Stack
