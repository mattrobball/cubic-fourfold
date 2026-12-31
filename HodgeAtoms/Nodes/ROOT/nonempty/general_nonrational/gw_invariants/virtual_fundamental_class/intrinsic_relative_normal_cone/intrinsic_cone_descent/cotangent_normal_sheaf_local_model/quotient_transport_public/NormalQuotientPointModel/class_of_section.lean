module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique

/-!
# The class of a point of a quotient with a section of its torsor

Under the comparison of a geometric quotient with a quotient stack of sheaves, the class of an object
whose geometric torsor has a section is the class of the image of this section in the cone.
-/

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u v

/-- Let `m` be a point model comparing a geometric quotient `[C/A]` with a quotient stack of sheaves
`[B₁/B₀]`, and let `z` be an object whose geometric torsor has a section `e`. Then the class of the
corresponding object of `[B₁/B₀]` is the class of the point of the cone which is the image of `e`. -/
theorem NormalQuotientPointModel.class_of_section {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{max schemeLevel sheafLevel}]
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geometry : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (m : NormalQuotientPointModel δ d tests geometry picard) (z : K)
    (e : (Over.post tests ⋙ Over.map (m.base.inv.app z)).obj (Over.mk (𝟙 (picard.obj z).base)) ⟶
      Over.mk (geometry.obj z).fiber.π) :
    quotientObjectClass (picard.obj z).base
        (show sliceQuotientObjects J B₀ B₁ d (picard.obj z).base from (picard.obj z).fiber) =
      (cokernel.π d).hom.app (op (picard.obj z).base)
        (m.conePoints.hom.app (op (picard.obj z).base)
          (ULift.up (e.left ≫ (geometry.obj z).fiber.eps))) := by
  have h₁ := quotientObjectClass_spec (picard.obj z).base
    (show sliceQuotientObjects J B₀ B₁ d (picard.obj z).base from (picard.obj z).fiber)
    (Over.mk (𝟙 (picard.obj z).base)) ((m.sections z).hom.app (op _) (ULift.up e))
  have h₂ := m.overCone z (Over.mk (𝟙 (picard.obj z).base)) e
  have h₃ : (cokernel d).obj.map (𝟙 (picard.obj z).base).op (quotientObjectClass (picard.obj z).base
      (show sliceQuotientObjects J B₀ B₁ d (picard.obj z).base from (picard.obj z).fiber)) = _ :=
    ConcreteCategory.congr_hom ((cokernel d).obj.map_id (op (picard.obj z).base)) _
  exact h₃.symm.trans (h₁.symm.trans (congrArg _ h₂))

end HodgeAtoms.Stack
