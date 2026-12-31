module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.base_ring_map_pulled_sections
public import Mathlib.CategoryTheory.Subterminal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SubterminalSheaves

public section

open CategoryTheory CategoryTheory.Sheaf Opposite

namespace HodgeAtoms.Stack

universe w

variable {C D C' D' : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory C']
  [SmallCategory D'] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}

theorem squareBaseRingMap_pulledBackRingSections_of_subterminal
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    {V : C} {U : D} {U' : C'} {W : D'}
    (σ : (f.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (τ : (g.geometric.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj U))).obj.obj (op W))
    (σ' : (h.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U'))
    (τ' : (f'.geometric.L.obj ((presheafToSheaf J' (Type w)).obj (yoneda.obj U'))).obj.obj (op W))
    (hV : IsSubterminal V) (z : R.obj.obj (op V)) :
    cotangentPulledBackRingSections g.geometric
        (RingedToposMorphism.squareBaseRingMap f f' h g e).1 τ
        (cotangentPulledBackRingSections f.geometric (𝟙 _) σ z) =
      cotangentPulledBackRingSections f'.geometric (𝟙 _) τ'
        (cotangentPulledBackRingSections h.geometric h.structureMap σ' z) := by
  refine squareBaseRingMap_pulledBackRingSections f f' h g e σ τ σ' τ' ?_ z
  have hy : IsSubterminal (yoneda.obj V) := by
    intro Z a b
    ext X x
    exact hV (a.app X x) (b.app X x)
  let := h.geometric.preservesFiniteLimits
  let := f'.geometric.preservesFiniteLimits
  let F := presheafToSheaf J (Type w) ⋙ h.geometric.L ⋙ f'.geometric.L
  have hs := Stacks.CategoryTheory.IsSubterminal.map_of_preservesFiniteLimits F hy
  exact hs _ _

end HodgeAtoms.Stack
