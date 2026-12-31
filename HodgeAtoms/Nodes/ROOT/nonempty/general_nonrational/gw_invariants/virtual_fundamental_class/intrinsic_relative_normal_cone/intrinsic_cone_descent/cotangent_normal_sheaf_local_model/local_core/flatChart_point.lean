module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChart_transport

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The point of a chart written through the scheme charts of the étale site and through its
tautological point is the same object of the big flat site, and the realizations of a map of
quasi-coherent sheaves, their duals and the tests agree there. -/
theorem flatChart_point_heq {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    {S : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (chart : RelativeConeEmbeddingChart p) {H : QuasicoherentSheaf chart.U}
    (hc : (@Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj.IsQuasicoherent)
    (d : @Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion) ⟶ H)
    (d' : (⟨(@Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj, hc⟩ :
        QuasicoherentSheaf chart.U) ⟶ H) (hd : HEq d d') :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let O := site.structureSheafAsSmall.{0,1,1}
    let w := (map chart.toSource).obj
      (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ : (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck)
    let q := (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj w
    let hq : (AsSmall.down.obj q).base.left = chart.U := w.fiber.2
    let Z := normalSheafChartEtaleObject chart
    let q' : AsSmall.{1} F.CoGrothendieck := ((schemeChartToBigFlat F) ⋙ AsSmall.up).obj Z
    let hq' : (AsSmall.down.obj q').base.left = chart.U :=
      (Z.toX.app ⟨op chart.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 chart.U))) |>.2
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hq ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let toFlat' : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q')) :=
      hq' ▸ (flatSlice_vectorModuleRealization F site q').choose_spec.choose
    q = q' ∧ HEq (normalSheafChartTests F q hq) (normalSheafChartTests F q' hq') ∧
      HEq (toFlat.obj (@Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)))
        (toFlat'.obj (⟨(@Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj, hc⟩ :
        QuasicoherentSheaf chart.U)) ∧
      HEq (toFlat.obj H) (toFlat'.obj H) ∧ HEq (toFlat.map d) (toFlat'.map d') ∧
      HEq (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{1} (ringCatSheaf (O.over q))))).map (toFlat.map d).op))
        (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{1} (ringCatSheaf (O.over q'))))).map (toFlat'.map d').op)) ∧
      HEq ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{1} (ringCatSheaf (O.over q))))).map (toFlat.map d).op)))
        ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{1} (ringCatSheaf (O.over q'))))).map (toFlat'.map d').op))) := by
  intro O w q hq Z q' hq' toFlat toFlat'
  let _ : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have h : q = q' := rfl
  have hM : (@Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)) =
      (⟨(@Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj, hc⟩ :
        QuasicoherentSheaf chart.U) := rfl
  have h₁ := flatChart_tests_heq F h hq hq'
  have h₂ := flatChart_obj_eq F site h hq hq' hM
  have h₃ := flatChart_obj_eq F site h hq hq' (rfl : H = H)
  have h₄ := flatChart_map_heq F site h hq hq' hM rfl hd
  have h₅ := flatChart_dual_heq F site h hq hq' hM rfl hd
  have h₆ := flatChart_dualSheaf_heq F site h hq hq' hM rfl hd
  with_reducible exact ⟨h, h₁, h₂, h₃, h₄, h₅, h₆⟩

end HodgeAtoms.Stack.CotangentLocal
