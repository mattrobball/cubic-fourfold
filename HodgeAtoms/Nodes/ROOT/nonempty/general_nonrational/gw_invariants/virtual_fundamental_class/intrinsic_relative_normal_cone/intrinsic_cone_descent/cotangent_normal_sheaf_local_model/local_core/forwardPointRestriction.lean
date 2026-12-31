module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

universe schemeLevel sheafLevel u

universe v

set_option backward.isDefEq.respectTransparency false in
theorem normalPointScalarRestriction {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P : NormalQuotientPointModel δ d tests geom picard) (z : K)
    {T : Scheme.{schemeLevel}} (h : (geom.obj z).base.left = T) (s : Γ(T, ⊤))
    (W : Over (picard.obj z).base)
    (e : (Over.post tests ⋙ Over.map (P.base.inv.app z)).obj W ⟶ Over.mk (geom.obj z).fiber.π) :
    (tests.map W.hom).left.appTop (((P.base.inv.app z).left ≫ eqToHom h).appTop s) =
      ((e.left ≫ (geom.obj z).fiber.π).left ≫ eqToHom h).appTop s := by
  have he : e.left ≫ (geom.obj z).fiber.π =
      tests.map W.hom ≫ P.base.inv.app z := Over.w e
  rw [he]
  change _ = (((tests.map W.hom).left ≫ (P.base.inv.app z).left) ≫ eqToHom h).appTop s
  have aux {X Y Z : Scheme.{schemeLevel}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ T) :
      f.appTop ((g ≫ k).appTop s) = ((f ≫ g) ≫ k).appTop s := by
    rw [Category.assoc]
    exact congrArg (fun l => l s) (Scheme.Hom.comp_appTop f (g ≫ k)).symm
  exact aux _ _ _

end HodgeAtoms.Stack.CotangentLocal
