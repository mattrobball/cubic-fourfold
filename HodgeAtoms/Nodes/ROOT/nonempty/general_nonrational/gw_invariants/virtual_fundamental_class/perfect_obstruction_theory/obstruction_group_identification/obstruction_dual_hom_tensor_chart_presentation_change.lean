module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_scheme_model

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe w p q r v u

/-- Applying a localization lift to a derived direct image of a module in degree
zero gives isomorphic objects for different choices of the two derived categories. -/
theorem lift_directImage_single_change_derived
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (iS : HasDerivedCategory.{p} (SheafOfModules.{w} (ringCatSheaf S)))
    (iR : HasDerivedCategory.{p} (SheafOfModules.{w} (ringCatSheaf R)))
    (jS : HasDerivedCategory.{q} (SheafOfModules.{w} (ringCatSheaf S)))
    (jR : HasDerivedCategory.{r} (SheafOfModules.{w} (ringCatSheaf R)))
    (M : SheafOfModules.{w} (ringCatSheaf S))
    {A : Type u} [Category.{v} A]
    (F : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ ⥤ A)
    (hF : (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
      (ComplexShape.up ℤ)).IsInvertedBy F) :
    Nonempty ((Localization.lift F hF (@DerivedCategory.Q _ _ _ jR)).obj
        ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ jS jR hAdd).obj
          ((@DerivedCategory.singleFunctor _ _ _ jS 0).obj M)) ≅
      (Localization.lift F hF (@DerivedCategory.Q _ _ _ iR)).obj
        ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iS iR hAdd).obj
          ((@DerivedCategory.singleFunctor _ _ _ iS 0).obj M))) := by
  let X := (CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj M
  let Ri := @unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iS iR hAdd
  let Rj := @unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ jS jR hAdd
  let Qi := @DerivedCategory.Q _ _ _ iR
  let Qj := @DerivedCategory.Q _ _ _ jR
  let Y := Ri.obj ((@DerivedCategory.Q _ _ _ iS).obj X)
  let E := Qi.objPreimage Y
  let ei : Y ≅ Qi.obj E := (Qi.objObjPreimageIso Y).symm
  obtain ⟨ej⟩ := unboundedTotalDirectImage_Q_iso_change_derived φ iS iR jS jR X E ⟨ei⟩
  let si := Ri.mapIso ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ iS 0).app M)
  let sj := Rj.mapIso ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ jS 0).app M)
  exact ⟨(Localization.lift F hF Qj).mapIso (sj ≪≫ ej) ≪≫
    (Localization.fac F hF Qj).app E ≪≫ ((Localization.fac F hF Qi).app E).symm ≪≫
    (Localization.lift F hF Qi).mapIso (si ≪≫ ei).symm⟩

end HodgeAtoms.Stack
