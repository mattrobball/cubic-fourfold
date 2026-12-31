module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
import StacksFrontier.CategoryTheory.Sites.Modules.LocalizationRingedSites.CocontinuousLocalizedMate

public section

open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

variable {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : C ⥤ D) (R : Sheaf J CommRingCat.{1}) (O : Sheaf K CommRingCat.{1})
    (ρ : R.obj ⟶ g.op ⋙ O.obj)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) (L : StructureSheafLinearPicardStack K O P)
    (M : StructureSheafLinearPicardStack J R (g.op.toPseudofunctor.comp P))
    (H : ChartScalarReindex g R O ρ P L M)

set_option backward.isDefEq.respectTransparency false

/-- Identified vertical maps agree in the total category after changing base. -/
theorem chartReindexVertical (c : C) {x y v w : P.obj ⟨op (g.obj c)⟩}
    (h : x = v) (k : y = w) {a : x ⟶ y} {b : v ⟶ w} (hab : HEq a b) :
    HEq ((coGrothendieckPrecomp g P).map ((ι (g.op.toPseudofunctor.comp P) c).map a))
      ((ι P (g.obj c)).map b) := by
  erw [coGrothendieckPrecomp_ι g P c a]
  exact Stacks.CategoryTheory.Functor.map_heq_of_heq_cocontinuousLocalizedMate _ h k hab

include H in
/-- The scalar-zero comparison in the total category commutes with change of base. -/
theorem chartReindexZero (c : C) (x : P.obj ⟨op (g.obj c)⟩) :
    HEq ((coGrothendieckPrecomp g P).map ((ι (g.op.toPseudofunctor.comp P) c).map
        ((M.scalarZero c).hom.app x)))
      ((ι P (g.obj c)).map ((L.scalarZero (g.obj c)).hom.app x)) := by
  refine chartReindexVertical g P c ?_ ?_ (H.zero c x)
  · change (M.scalar c 0).obj x = (L.scalar (g.obj c) 0).obj x
    erw [H.scalar, map_zero]
  · change (M.monoidal c).tensorUnit = (L.monoidal (g.obj c)).tensorUnit
    exact congrArg (fun N : MonoidalCategory (P.obj ⟨op (g.obj c)⟩) =>
      @MonoidalCategoryStruct.tensorUnit _ _ N.toMonoidalCategoryStruct) (H.monoidal c)

include H in
/-- The multiplication constraint in the total category commutes with change of base. -/
theorem chartReindexMul (c : C) (s t : R.obj.obj (op c)) (x : P.obj ⟨op (g.obj c)⟩) :
    HEq ((coGrothendieckPrecomp g P).map ((ι (g.op.toPseudofunctor.comp P) c).map
        ((M.scalarMul c s t).hom.app x)))
      ((ι P (g.obj c)).map ((L.scalarMul (g.obj c)
        ((ρ.app (op c)).hom s) ((ρ.app (op c)).hom t)).hom.app x)) := by
  refine chartReindexVertical g P c ?_ ?_ (H.mul c s t x)
  · erw [H.scalar, map_mul]
  · erw [H.scalar, H.scalar]

end HodgeAtoms.Stack
