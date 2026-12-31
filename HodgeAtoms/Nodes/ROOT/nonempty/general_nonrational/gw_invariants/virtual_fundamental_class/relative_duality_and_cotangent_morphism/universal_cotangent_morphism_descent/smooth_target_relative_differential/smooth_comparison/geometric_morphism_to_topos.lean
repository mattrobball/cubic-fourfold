module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory

universe w

/-- Package a project `GeometricMorphism J K` as a `Stacks.MorphismOfTopoi`. -/
abbrev geometricMorphismToMorphismOfTopoi
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (gm : GeometricMorphism J K) :
    Stacks.MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)) where
  pushforward := gm.R
  inverseImage := gm.L
  adj := gm.adj
  preservesFiniteLimits := gm.preservesFiniteLimits

end HodgeAtoms.Stack
