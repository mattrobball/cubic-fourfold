module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- Pull back the section along a change of base of the point of the quotient.
The resulting test is isomorphic to the scheme of the given point, with the same
image in the geometric cone under this isomorphism. -/
theorem NormalQuotientPointModel.transport_section {U : Scheme.{u}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {V : D} {J : GrothendieckTopology (Over V)}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max u v}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : Over V ⥤ Over U}
    {geometry : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (m : NormalQuotientPointModel.{u,v} δ d tests geometry picard) (z : K)
    {T : Over U} (x : T ⟶ C) (j : (geometry.obj z).base ≅ T)
    (σ : (geometry.obj z).base ⟶ (geometry.obj z).fiber.E)
    (hσ : σ ≫ (geometry.obj z).fiber.eps = j.hom ≫ x)
    {Y : D} (ρ : Y ≅ (picard.obj z).base.left) :
    let W : Over V := Over.mk (ρ.hom ≫ (picard.obj z).base.hom)
    ∃ g : tests.obj W ≅ T, g.hom ≫ x =
      tests.map (Over.homMk ρ.hom : W ⟶ (picard.obj z).base) ≫
        m.base.inv.app z ≫ σ ≫ (geometry.obj z).fiber.eps := by
  intro W
  let r : W ≅ (picard.obj z).base := Over.isoMk ρ rfl
  refine ⟨tests.mapIso r ≪≫ (m.base.app z).symm ≪≫ j, ?_⟩
  refine (Category.assoc (tests.map r.hom) (m.base.inv.app z ≫ j.hom) x).trans ?_
  exact congrArg (tests.map r.hom ≫ ·) ((Category.assoc _ _ _).trans (congrArg (m.base.inv.app z ≫ ·) hσ.symm))


end HodgeAtoms.Stack
