module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.point_pasting
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SubterminalSheaves
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationSliceGlueingSubterminalFull
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
open Opposite

include e in
set_option backward.isDefEq.respectTransparency false in
/-- A mono test over the base is subterminal. The represented comparison
and left exactness keep this property along the other side of the square. -/
theorem markedOpenSubterminal {A : Type*} [Category* A] {U : A}
    (P : D ⥤ Over U) [P.Faithful] (V : C) (W : D)
    [Mono (P.obj W).hom]
    (r : f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)) ≅
      (presheafToSheaf K (Type (u+1))).obj (yoneda.obj W))
    (Z : D') :
    Subsingleton (((h.comp f').geometric.L.obj
      ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op Z)) := by
  have hw : IsSubterminal W := by
    intro B x y
    apply P.map_injective
    apply Over.OverMorphism.ext
    apply (cancel_mono (P.obj W).hom).mp
    rw [Over.w, Over.w]
  let T := (presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)
  let L := presheafToSheaf K (Type (u+1)) ⋙ g.geometric.L
  have : Limits.PreservesFiniteLimits g.geometric.L := g.geometric.preservesFiniteLimits
  have hy := Stacks.CategoryTheory.IsSubterminal.map_of_preservesFiniteLimits
    (presheafToSheaf K (Type (u+1))) (Stacks.CategoryTheory.IsSubterminal.yonedaObj hw)
  have ht := Stacks.CategoryTheory.IsSubterminal.map_of_preservesFiniteLimits g.geometric.L hy
  let i : (h.comp f').geometric.L.obj T ≅ L.obj (yoneda.obj W) :=
    (e.toGeometricIso.alpha.app T).symm ≪≫ g.geometric.L.mapIso r
  constructor
  intro x y
  apply yonedaEquiv.symm.injective
  apply (((sheafificationAdjunction K' (Type (u+1))).homEquiv (yoneda.obj Z)
    ((h.comp f').geometric.L.obj T)).symm).injective
  apply (cancel_mono i.hom).mp
  exact ht _ _

end HodgeAtoms.Stack
