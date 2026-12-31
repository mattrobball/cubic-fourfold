module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentBaseRingMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentBaseRingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.cotangentMap_isIso_of_inverseImage
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe w u

section SingleSite

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]



set_option backward.isDefEq.respectTransparency false in
theorem isIso_ringedCotangentBaseRingMap {A A' C : Sheaf J CommRingCat.{w}}
    (φ : A ⟶ C) (φ' : A' ⟶ C) (a : A ⟶ A') (h : φ = a ≫ φ') [IsIso a]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))] :
    IsIso (ringedCotangentBaseRingMap φ φ' a h) := by
  have hid : IsIso (RingedToposMorphism.id C).structureMap := by
    exact (inferInstance : IsIso ((RingedToposMorphism.inverseImageIdentityComparison J).hom.app C))
  unfold ringedCotangentBaseRingMap
  dsimp only
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
  · infer_instance
  · apply cotangentMap_isIso_of_inverseImage

end SingleSite
end HodgeAtoms.Stack
