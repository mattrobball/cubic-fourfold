module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrow
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack







/-- Scalar multiplication on a Picard arrow with the pullback of the scalar
identified explicitly at its source. -/
def normalPicardScaledArrowFrom {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P) {x y : P.CoGrothendieck} (f : x ⟶ y)
    (s : O.obj.obj (op y.base)) (r : O.obj.obj (op x.base))
    (over : r = O.obj.map f.base.op s) :
    (⟨x.base, (L.scalar x.base r).obj x.fiber⟩ : P.CoGrothendieck) ⟶
      ⟨y.base, (L.scalar y.base s).obj y.fiber⟩ :=
  let scaled (t : O.obj.obj (op x.base)) : P.CoGrothendieck :=
    ⟨x.base, (L.scalar x.base t).obj x.fiber⟩
  eqToHom (congrArg scaled over) ≫ normalPicardScaledArrow L f s








end HodgeAtoms.Stack
