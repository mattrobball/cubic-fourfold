module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The atlas structure map of an algebraic-space stack is the map induced by its atlas. -/
@[blueprint "stack_over_alg_space_atlas_str"]
theorem stackOverOfAlgSpace_atlasStr {S : Scheme.{u}}
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (A : SmoothAtlas (StackOver.ofAlgSpace M).X.toSchPseudofunctor) :
    (StackOver.ofAlgSpace M).atlasStr A =
      yoneda.preimage (homOfStrongTrans (A.map.vcomp (StackOver.ofAlgSpace M).toBase)) := by
  apply Functor.map_injective yoneda
  rw [yoneda.map_preimage]
  ext U g
  let φ := homOfStrongTrans (A.map.vcomp (StackOver.ofAlgSpace M).toBase)
  change g ≫ φ.app (op A.U) (𝟙 A.U) = φ.app U g
  have hnat := NatTrans.naturality_apply φ g.op (𝟙 A.U)
  have hid : (yoneda.obj A.U).map g.op (𝟙 A.U) = g := Category.comp_id g
  rw [hid] at hnat
  exact hnat.symm

end HodgeAtoms.Stack
