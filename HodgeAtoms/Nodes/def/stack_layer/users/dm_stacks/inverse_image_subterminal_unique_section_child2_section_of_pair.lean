module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A section pair to an object over `A`, together with a section of the subterminal presheaf
over that object, gives a section of the inverse image of its sheafification. -/
@[blueprint "inverse_image_subterminal_unique_section_child2_section_of_pair"]
theorem inverseImage_denseOpenSubterminal_nonempty_of_sectionPair
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (A : Set (dmFiniteTypeProperStacks.points Y))
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hz : Nonempty ((denseOpenSubterminal Y A).obj (op V)))
    (hsp : Nonempty (((sectionPairFunctor φ hY hX).obj V).obj.obj (op W'))) :
    Nonempty (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
      ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
        (denseOpenSubterminal Y A))).obj.obj (op W')) := by
  obtain ⟨z⟩ := hz
  obtain ⟨sp⟩ := hsp
  let pt := HodgeAtoms.dmSectionPairPoint φ hY hX sp
  let zy : yoneda.obj V ⟶ denseOpenSubterminal Y A := yonedaEquiv.symm z
  exact ⟨(((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
    (((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map zy))).hom.app
      (op W')) pt⟩

end HodgeAtoms.Stack
