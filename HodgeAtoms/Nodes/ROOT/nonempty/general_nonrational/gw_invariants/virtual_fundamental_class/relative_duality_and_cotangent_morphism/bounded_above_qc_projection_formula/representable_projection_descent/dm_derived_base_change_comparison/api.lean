module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

universe u

/-- The derived base change comparison of a 2-fibre square is the derived base
change comparison for the specified square cell, with the projections of the
2-fibre product, its commutation cell, and the selected composition
comparisons. -/
theorem dmDerivedBaseChangeComparison_eq
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g)) :
    let P := twoFibreProductStack f g
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    dmDerivedBaseChangeComparison f g hX hS hT hP =
      dmDerivedBaseChangeComparisonOfCell f g p q
        (twoFibreProductComm.{u, u + 1} f g) hX hS hP hT
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP g q)
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP f p) := by
  rfl

end HodgeAtoms.Stack
