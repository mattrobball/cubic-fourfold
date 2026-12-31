module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_differential_cotangent_map
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The cotangent pullback map of an identity morphism over an arbitrary base scheme is
the canonical pullback unitor. -/
@[blueprint "scheme_differential_cotangent_map_id"]
theorem schemeDifferentialCotangentMap_id {X S : Scheme.{u}} (g : X ⟶ S) :
    schemeDifferentialCotangentMap (𝟙 X) g (Category.id_comp g) =
      (Scheme.Modules.pullbackId X).hom.app (schemeDifferentialPair g).1 := by
  refine (schemeDifferentialCotangentMap_eq_of_adj_d (𝟙 X) g (Category.id_comp g) ?_).symm
  intro U b
  have key := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply (𝟙 X)
    ((Scheme.Modules.pullbackId X).hom.app (schemeDifferentialPair g).1) U
    ((schemeDifferentialPair g).2.d b)
  refine Eq.trans key ?_
  show ((Scheme.Modules.pullbackId X).hom.app (schemeDifferentialPair g).1).app U
    (Scheme.Hom.pullbackSections (𝟙 X) (schemeDifferentialPair g).1 U
      ((schemeDifferentialPair g).2.d b)) = (schemeDifferentialPair g).2.d b
  exact Scheme.Hom.pullbackSections_id _ _ _

end HodgeAtoms
