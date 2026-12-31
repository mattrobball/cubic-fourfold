module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.section_test

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u v

/-- Extract the base isomorphism of a roof comparison at a point `z` and transport
a section of the geometric torsor along it. The resulting test scheme over the
chart base is isomorphic to the given test scheme, with the same cone image. -/
theorem normalChartSectionTest
    {D : Type*} [Category* D] {V : D} {J : GrothendieckTopology (Over V)}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max u v}} {d : B₀ ⟶ B₁}
    {representativePic Pic : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    {α : representativePic ⟶ Pic}
    {comparison : abelianQuotientStack J B₀ B₁ d ⟶
      (Over.forget V).op.toPseudofunctor.comp representativePic}
    {Us : Scheme.{u}} {A₀ C₀ : Over Us} [GrpObj A₀] [ModObj A₀ C₀]
    {δ₀ : A₀ ⟶ C₀} {tests : Over V ⥤ Over Us}
    {Kc : Type*} [Category* Kc] {geometry : Kc ⥤ (quotientSlice A₀ C₀).CoGrothendieck}
    {picard : Kc ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (pointModel : NormalQuotientPointModel.{u, v} δ₀ d tests geometry picard)
    {Zc : Type*} [Category* Zc] {Tt : Zc ⥤ Pic.CoGrothendieck} {Gt : Zc ⥤ Kc}
    (N : Tt ≅ (Gt ⋙ picard) ⋙ Pseudofunctor.CoGrothendieck.map comparison ⋙
      (sliceTotalComparison representativePic V ⋙
        CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget representativePic) V) ⋙
          Pseudofunctor.CoGrothendieck.map α)
    (z : Zc) {T : Over Us} (x : T ⟶ C₀) (j : (geometry.obj (Gt.obj z)).base ≅ T)
    (σ : (geometry.obj (Gt.obj z)).base ⟶ (geometry.obj (Gt.obj z)).fiber.E)
    (hσ : σ ≫ (geometry.obj (Gt.obj z)).fiber.eps = j.hom ≫ x) :
    ∃ ρ : (Tt.obj z).base ⟶ (picard.obj (Gt.obj z)).base.left,
      ρ = (N.hom.app z).base ∧
      let W : Over V := Over.mk (ρ ≫ (picard.obj (Gt.obj z)).base.hom)
      ∃ g : tests.obj W ≅ T, g.hom ≫ x =
        tests.map (Over.homMk ρ : W ⟶ (picard.obj (Gt.obj z)).base) ≫
          pointModel.base.inv.app (Gt.obj z) ≫ σ ≫ (geometry.obj (Gt.obj z)).fiber.eps := by
  let e : (Tt.obj z).base ≅ (picard.obj (Gt.obj z)).base.left :=
    (Pseudofunctor.CoGrothendieck.forget Pic).mapIso (N.app z)
  exact ⟨e.hom, rfl, pointModel.transport_section (Gt.obj z) x j σ hσ e⟩

end HodgeAtoms.Stack
