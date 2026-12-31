module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.RefinedGysinGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u







/-- The pulled-back normal finite locally free module on `W = Z ×_Y Y'`. -/
abbrev RefinedGysinGeometry.normalModule {B : Scheme.{u}} {Y' Y Z : StackOver B}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (F : RefinedGysinGeometry i g d hW) :
    StackFiniteLocallyFreeModule (StackOver.twoFibreProduct g i).X :=
  stackFiniteLocallyFree_pullback (StackOver.twoFibreProductSnd g i).left F.baseNormalModule

end HodgeAtoms.Stack
