module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck (ι)
set_option backward.isDefEq.respectTransparency false
variable {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)
    (y : (totalStack Pic).CoGrothendieck)

/-- Flattening the unit arrow gives the inverse Picard unit constraint. -/
theorem normalNativeUnitMap :
    let x := (totalStackComparison Pic).obj y
    (totalStackComparison Pic).map (scalarEta L y) =
      (ι Pic x.base).map ((L.scalarOne x.base).inv.app x.fiber) := by
  rw [scalarEta_apply, nativeScalarOne_hom_app, totalStackComparison_ι]
  exact coGrothendieckPrecomp_ι _ _ _ _

/-- Flattening the zero arrow gives the Picard zero constraint. -/
theorem normalNativeZeroMap :
    let x := (totalStackComparison Pic).obj y
    (totalStackComparison Pic).map (scalarZeta L y) =
      (ι Pic x.base).map ((L.scalarZero x.base).hom.app x.fiber) := by
  rw [scalarZeta_apply, nativeScalarZero_hom_app, totalStackComparison_ι]
  exact coGrothendieckPrecomp_ι _ _ _ _

end HodgeAtoms.Stack
