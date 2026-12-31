module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.section_test

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.quotient_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.roof_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientPointModel

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u v


set_option backward.isDefEq.respectTransparency false in
/-- Transport the atlas section and the Picard comparison together along the
identification of a chart quotient with the conormal translation quotient. -/
theorem conormalChartSectionTest
    {D : Type*} [Category* D] {V : D} {J : GrothendieckTopology (Over V)}
    {a : Arrow (Sheaf J AddCommGrpCat.{max u v})}
    {representativePic Pic : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (α : representativePic ⟶ Pic)
    (comparison : abelianQuotientStack J a.left a.right a.hom ⟶
      (Over.forget V).op.toPseudofunctor.comp representativePic)
    {U : Scheme.{u}} {I H : QuasicoherentSheaf U} (d : I ⟶ H) {Q : StackOver U}
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor)
    (hq : Q = conormalTranslationQuotient d)
    (h : isConormalQuotientAtlasAlong d (conormalTranslationQuotient d)
      (hq ▸ atlas) (𝟙 (StackOver.toOver (conormalTranslationQuotient d))))
    {tests : Over V ⥤ Over U}
    {G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack J a.left a.right a.hom).CoGrothendieck}
    (pm : conormalQuotientPointModel d a tests G)
    {Tt : Q.X.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck}
    (N : Tt ≅ (hq ▸ G : Q.X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack J a.left a.right a.hom).CoGrothendieck) ⋙
      Pseudofunctor.CoGrothendieck.map comparison ⋙
      (sliceTotalComparison representativePic V ⋙
        CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget representativePic) V) ⋙
          Pseudofunctor.CoGrothendieck.map α)
    (T : Over U) (x : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X) :
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    let z : Q.X.toSchPseudofunctor.CoGrothendieck :=
      ⟨T.left, (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩⟩
    ∃ (L : Q.X.toSchPseudofunctor.CoGrothendieck ⥤
        (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck)
      (N' : Tt ≅ (L ⋙ G) ⋙ Pseudofunctor.CoGrothendieck.map comparison ⋙
        (sliceTotalComparison representativePic V ⋙
          CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget representativePic) V) ⋙
            Pseudofunctor.CoGrothendieck.map α),
      let b := (conormalQuotientTotal d).obj (L.obj z)
      ∃ (σ : b.base ⟶ b.fiber.E) (_ : σ ≫ b.fiber.π = 𝟙 _)
        (ρ : (Tt.obj z).base ⟶ (G.obj (L.obj z)).base.left),
        ρ = (N'.hom.app z).base ∧
        let W : Over V := Over.mk (ρ ≫ (G.obj (L.obj z)).base.hom)
        ∃ g : tests.obj W ≅ T, g.hom ≫ x =
          tests.map (Over.homMk ρ : W ⟶ (G.obj (L.obj z)).base) ≫
            pm.base.inv.app (L.obj z) ≫ σ ≫ b.fiber.eps := by
  subst Q
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  intro z
  obtain ⟨j, σ, _, hπ, hε⟩ := h.exists_section T x
  refine ⟨𝟭 _, N, σ, hπ, ?_⟩
  exact normalChartSectionTest (Gt := 𝟭 _) (comparison := comparison) (α := α) pm N z x j σ hε

end HodgeAtoms.Stack
