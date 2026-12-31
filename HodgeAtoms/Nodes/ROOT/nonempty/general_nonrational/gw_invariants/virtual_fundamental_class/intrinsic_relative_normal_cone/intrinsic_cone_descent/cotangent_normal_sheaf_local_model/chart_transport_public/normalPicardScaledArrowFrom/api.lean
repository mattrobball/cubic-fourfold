module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_laws

public noncomputable section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

variable {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)

/-- In the fibre formula, the change of scalar is inserted just before restriction. -/
theorem normalPicardScaledArrowFrom_eq {x y : P.CoGrothendieck} (f : x ⟶ y)
    (s : O.obj.obj (op y.base)) (r : O.obj.obj (op x.base)) (h : r = O.obj.map f.base.op s) :
    normalPicardScaledArrowFrom L f s r h =
      ⟨f.base, (L.scalar x.base r).map f.fiber ≫
        eqToHom (congrArg (fun a => (L.scalar x.base a).obj
          ((P.map f.base.op.toLoc).toFunctor.obj y.fiber)) h) ≫
        (L.scalarRestriction f.base s).inv.app y.fiber⟩ := by
  subst r
  simp only [normalPicardScaledArrowFrom, eqToHom_refl, Category.id_comp]

set_option quotPrecheck false in
local notation "A" => (show ScalarAction (O.obj ⋙ forget₂ CommRingCat RingCat) P from
  ⟨L.scalar, L.scalarMul, L.scalarOne, @L.scalarRestriction,
   L.mul_assoc, L.one_mul, L.mul_one, @L.restriction_mul, @L.restriction_one,
   L.restriction_id, @L.restriction_comp⟩)

/-- Scaling the identity with its prescribed source scalar gives the identity. -/
theorem normalPicardScaledArrowFrom_id (x : P.CoGrothendieck) (s : O.obj.obj (op x.base))
    (h : s = O.obj.map (𝟙 x : x ⟶ x).base.op s) :
    normalPicardScaledArrowFrom L (𝟙 x) s s h = 𝟙 _ := by
  rw [normalPicardScaledArrowFrom_eq]
  refine Hom.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.comp_id]
  exact ((A).rho_id_inv (c₀ := x.base) s x.fiber).symm

/-- Scaling arrows at compatible sections respects composition on the total category. -/
theorem normalPicardScaledArrowFrom_comp {x y z : P.CoGrothendieck} (f : x ⟶ y) (g : y ⟶ z)
    (s : O.obj.obj (op z.base)) (t : O.obj.obj (op y.base)) (r : O.obj.obj (op x.base))
    (hg : t = O.obj.map g.base.op s) (hf : r = O.obj.map f.base.op t)
    (h : r = O.obj.map (f ≫ g).base.op s) :
    normalPicardScaledArrowFrom L (f ≫ g) s r h =
      normalPicardScaledArrowFrom L f t r hf ≫ normalPicardScaledArrowFrom L g s t hg := by
  subst hg hf
  rw [normalPicardScaledArrowFrom_eq]
  simp only [normalPicardScaledArrowFrom, eqToHom_refl, Category.id_comp]
  refine Hom.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.comp_id]
  simp only [normalPicardScaledArrow, categoryStruct_comp_fiber,
    Functor.map_comp, Category.assoc]
  have hn := (L.scalarRestriction f.base (O.obj.map g.base.op s)).inv.naturality g.fiber
  simp only [Functor.comp_map] at hn
  rw [← reassoc_of% hn]
  erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  refine congrArg ((L.scalar x.base (O.obj.map f.base.op (O.obj.map g.base.op s))).map f.fiber ≫ ·) ?_
  refine congrArg ((L.scalar x.base (O.obj.map f.base.op (O.obj.map g.base.op s))).map ((P.map f.base.op.toLoc).toFunctor.map g.fiber) ≫ ·) ?_
  exact ((A).rho_comp_inv g.base f.base s z.fiber).symm

end HodgeAtoms.Stack
