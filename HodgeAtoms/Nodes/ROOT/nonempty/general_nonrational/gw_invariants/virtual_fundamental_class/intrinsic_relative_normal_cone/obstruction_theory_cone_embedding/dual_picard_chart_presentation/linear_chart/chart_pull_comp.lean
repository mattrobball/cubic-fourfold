module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.trivialized_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The underlying sheaf morphism of `(abelianQuotientStack.mapComp).inv` at `P` is
`(J₀.overMapPullbackComp (Type 1) a b).hom.app P.torsor.sheaf`, for a site with
`Type 1` objects, `Category.{1}` morphisms and sheaves of abelian groups in
`AddCommGrpCat.{1}`. -/
theorem chartPullComp_mapComp_inv {𝒞 : Type 1} [Category.{1} 𝒞]
    {J₀ : GrothendieckTopology 𝒞} {B₀ B₁ : Sheaf J₀ AddCommGrpCat.{1}} {d₀ : B₀ ⟶ B₁}
    {U V W₀ : 𝒞} (a : V ⟶ W₀) (b : W₀ ⟶ U) (P : sliceQuotientObjects J₀ B₀ B₁ d₀ U) :
    (((abelianQuotientStack J₀ B₀ B₁ d₀).mapComp b.op.toLoc a.op.toLoc).inv.toNatTrans.app P).toIso.hom.hom =
      (J₀.overMapPullbackComp (Type 1) a b).hom.app P.torsor.sheaf := by
  have hhom : (((abelianQuotientStack J₀ B₀ B₁ d₀).mapComp b.op.toLoc a.op.toLoc).hom.toNatTrans.app P).toIso.hom.hom =
      (J₀.overMapPullbackComp (Type 1) a b).inv.app P.torsor.sheaf := rfl
  have hid :
      (((abelianQuotientStack J₀ B₀ B₁ d₀).mapComp b.op.toLoc a.op.toLoc).inv.toNatTrans.app P).toIso.hom.hom ≫
      (((abelianQuotientStack J₀ B₀ B₁ d₀).mapComp b.op.toLoc a.op.toLoc).hom.toNatTrans.app P).toIso.hom.hom =
      𝟙 _ :=
    congrArg (fun k => k.toIso.hom.hom)
      (Cat.Hom.inv_hom_id_toNatTrans_app
        ((abelianQuotientStack J₀ B₀ B₁ d₀).mapComp b.op.toLoc a.op.toLoc) P)
  rw [hhom] at hid
  exact (cancel_mono ((J₀.overMapPullbackComp (Type 1) a b).inv.app P.torsor.sheaf)).mp
    (hid.trans ((J₀.overMapPullbackComp (Type 1) a b).hom_inv_id_app P.torsor.sheaf).symm)

/-- Evaluation of the fibre morphism of a composite in
`(abelianQuotientStack J A₀ A₁ dAb).CoGrothendieck`, for a site with `Type 1`
objects, `Category.{1}` morphisms and sheaves of abelian groups in
`AddCommGrpCat.{1}`. -/
theorem chartPullComp_comp_fiber_app
    {𝒞 : Type 1} [Category.{1} 𝒞] {J : GrothendieckTopology 𝒞}
    {A₀ A₁ : Sheaf J AddCommGrpCat.{1}} {dAb : A₀ ⟶ A₁}
    {x y z : (abelianQuotientStack J A₀ A₁ dAb).CoGrothendieck}
    (f : x ⟶ y) (g : y ⟶ z) (W : Over x.base)
    (p : x.fiber.torsor.sheaf.obj.obj (op W)) :
    (f ≫ g).fiber.toIso.hom.hom.hom.app (op W) p =
      z.fiber.torsor.sheaf.obj.map ((Over.mapComp f.base g.base).hom.app W).op
        (g.fiber.toIso.hom.hom.hom.app (op ((Over.map f.base).obj W))
          (f.fiber.toIso.hom.hom.hom.app (op W) p)) :=
  congrArg (fun k =>
    k.hom.app (op W)
      (g.fiber.toIso.hom.hom.hom.app (op ((Over.map f.base).obj W))
        (f.fiber.toIso.hom.hom.hom.app (op W) p)))
    (chartPullComp_mapComp_inv f.base g.base z.fiber)

end HodgeAtoms.Stack
