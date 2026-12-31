module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.pointed.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The inverse of the comparison with the section diagram, with its
projection written in the coordinates of the original test scheme. -/
theorem pointedEvaluation_marked_iso {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type v} [Category.{w} D] (W : D ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (s : B ⟶ E) (x : D),
      let e := pointedQuotientEvaluationFunctor G A hF W s
      let d := coherentActionUnitLabelledDiagram A hF B e.val e.property.1
      let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj (W.obj x).base)
        (B.obj x) (s.app x) (W.obj x).fiber
      ∀ (t : (sliceExtension F).CoGrothendieck)
        (j : (sliceExtensionTotalComparison F).obj t ≅ d.val.obj x)
        (χ : (B.obj x).left ⟶ t.base),
        (totalProj F).map j.hom ≫ (Over.forget S).map ((eqToIso d.property).hom.app x) ≫ χ =
          (sliceExtensionTotalComparisonProjection F).hom.app t →
        ∃ i : (⟨B.obj x, y⟩ : F.CoGrothendieck) ≅ (sliceExtensionTotalComparison F).obj t,
          i.hom.base.left = χ ≫ eqToHom t.fiber.2.symm := by
  intro H R B E s x e d y t j χ hj
  let h : d.val.obj x = ⟨B.obj x, y⟩ := pointedEvaluation_unit_object G A hF W s x
  refine ⟨(eqToIso h).symm ≪≫ j.symm, ?_⟩
  change (totalProj F).map (eqToHom h.symm ≫ j.inv) = _
  have hproj : (Over.forget S).map ((eqToIso d.property).hom.app x) =
      (totalProj F).map (eqToHom h) := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map]
  rw [hproj, ← Category.assoc, ← Functor.map_comp] at hj
  change (totalProj F).map (j.hom ≫ eqToHom h) ≫ χ = eqToHom t.fiber.2 at hj
  rw [← cancel_epi ((totalProj F).map (j.hom ≫ eqToHom h)), ← Functor.map_comp,
    ← Category.assoc _ χ, hj]
  simp
  rfl

end HodgeAtoms.Stack
