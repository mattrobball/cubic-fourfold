module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u v

set_option backward.isDefEq.respectTransparency false in
/-- The unit-on-sections property, unfolded at a test object and a test morphism. -/
theorem normalQuotientUnitOnSections_iff {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P : NormalQuotientPointModel δ d tests geom picard) (z w : K)
    (unit : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    {pushed : (abelianQuotientStack J B₀ B₁ d).obj ⟨op (picard.obj z).base⟩}
    (cell : (⟨(picard.obj z).base, pushed⟩ :
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck) ⟶ picard.obj w)
    (extend : ∀ W : Over (picard.obj z).base,
      (picard.obj z).fiber.torsor.sheaf.obj.obj (op W) → pushed.torsor.sheaf.obj.obj (op W)) :
    normalQuotientUnitOnSections P z w unit cell extend ↔
  ∀ (W : Over (picard.obj z).base)
      (e : (Over.post tests ⋙ Over.map (P.base.inv.app z)).obj W ⟶
        Over.mk (geom.obj z).fiber.π),
    ∃ e' : (Over.post tests ⋙ Over.map (P.base.inv.app w)).obj
        ((Over.map cell.base).obj W) ⟶
        Over.mk (geom.obj w).fiber.π,
      e'.left = e.left ≫ unit ∧
      (P.sections w).hom.app (op ((Over.map cell.base).obj W)) (ULift.up e') =
        cell.fiber.toIso.hom.hom.hom.app (op W)
          (extend W ((P.sections z).hom.app (op W) (ULift.up e))) := Iff.rfl

end HodgeAtoms.Stack
