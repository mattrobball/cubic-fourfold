module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level_map_reindex
import all HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level_map_reindex

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}

/-- The component of `relativeCechLevelMapReindex` at every fibre `T` is the identity. -/
theorem relativeCechLevelMapReindex_hom_app {I J : Type} (r : J → I) (f : F ⟶ G) (t : H ⟶ G)
    (T : LocallyDiscrete Cᵒᵖ) :
    ((relativeCechLevelMapReindex r f t).hom.as.app T) = 𝟙 _ := by
  unfold relativeCechLevelMapReindex
  rfl

end HodgeAtoms.Stack
