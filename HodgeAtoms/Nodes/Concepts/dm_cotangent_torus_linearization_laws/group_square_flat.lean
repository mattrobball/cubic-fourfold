module

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp

/-!
# The square of a flat group scheme is flat
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- The product `G ×_S G` is flat over `S`. -/
theorem gSqToS_flat (hFlat : Flat G.hom) :
    IsRepresentableWith (HoldsViaSome @Flat) (gSqToS (S := S) (G := G)) := by
  have hG : IsRepresentableWith (HoldsViaSome @Flat) (groupToBase (G := G)) :=
    schemeStackMap_representableFlat G.hom
  exact compositionRepresentable_of_comp
    (fun k l (hk : Flat k) (hl : Flat l) => (inferInstance : Flat (k ≫ l)))
    (gSqFst (S := S) (G := G)) (groupToBase (G := G))
    (twoFibreProductFst_isRepresentableWith (groupToBase (G := G)) (groupToBase (G := G)) hG) hG

end HodgeAtoms
