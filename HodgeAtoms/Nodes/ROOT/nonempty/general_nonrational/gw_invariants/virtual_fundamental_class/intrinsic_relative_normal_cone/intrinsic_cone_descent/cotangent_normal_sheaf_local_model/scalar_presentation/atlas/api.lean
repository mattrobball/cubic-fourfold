module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation.atlas_scaled.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation.atlas_zero.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

private theorem atlasFacts_smoothSurjective {U B : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (source : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (hG : Scheme.Modules.isFiniteLocallyFree U G.obj) (d : M ⟶ G)
    (quotientAction : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (quotientScale : conormalQuotientScalarModel d quotientAction)
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (atlasSection : ∀ (T : Over U) (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      letI := conormalTranslationGrpObjAdapter G
      letI := conormalTranslationAction d
      let atlasT := (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩
      T ⟶ ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).fiber.E)
    (α : Bicategory.Equivalence (conormalTranslationQuotient d).X.toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{1, 0} π source))
    (h : normalChartScalarPresentation π source ground hG d quotientAction quotientScale atlas atlasSection α) :
    ∃ (C₁ : Scheme.{0}) (e : C₁ ≅ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
        (ρ : (schemeStack C₁).toSchPseudofunctor ⟶
          TauCeti.Stack.twoFiberProduct.{1, 0} π source),
        IsRepresentableWith (HoldsViaSome @Smooth) ρ ∧
          IsRepresentableWith (HoldsViaSome @Surjective) ρ ∧
          Nonempty (ρ ≅ schemeStackMap e.hom ≫ atlas ≫ α.hom) := by
  obtain ⟨_, _, _, _, _, _, _, hsm, hsur⟩ := h
  let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left
  refine ⟨C, Iso.refl C, atlas ≫ α.hom, hsm, hsur, ⟨?_⟩⟩
  have hi : (show (schemeStack C).toSchPseudofunctor ⟶
      (schemeStack C).toSchPseudofunctor from schemeStackMap (𝟙 C)) ≅
      𝟙 (schemeStack C).toSchPseudofunctor := by
    rw [schemeStackMap_def, yoneda.map_id]
    exact Pseudofunctor.ofPresheafMapId (yoneda.obj C)
  exact (Bicategory.leftUnitor (atlas ≫ α.hom)).symm ≪≫
    Bicategory.whiskerRightIso hi.symm (atlas ≫ α.hom)

/-- What a scalar presentation of a conormal translation quotient gives for its atlas: a smooth
surjective presentation by the cone, the scaling of atlas points, and the atlas points that
represent the zero section. -/
theorem normalChartScalarPresentation_atlas {U B : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (source : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (hG : Scheme.Modules.isFiniteLocallyFree U G.obj) (d : M ⟶ G)
    (quotientAction : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (quotientScale : conormalQuotientScalarModel d quotientAction)
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (atlasSection : ∀ (T : Over U) (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      letI := conormalTranslationGrpObjAdapter G
      letI := conormalTranslationAction d
      let atlasT := (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩
      T ⟶ ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).fiber.E)
    (α : Bicategory.Equivalence (conormalTranslationQuotient d).X.toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{1, 0} π source))
    (h : normalChartScalarPresentation π source ground hG d quotientAction quotientScale atlas atlasSection α) :
    (∃ (C₁ : Scheme.{0}) (e : C₁ ≅ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
        (ρ : (schemeStack C₁).toSchPseudofunctor ⟶
          TauCeti.Stack.twoFiberProduct.{1, 0} π source),
        IsRepresentableWith (HoldsViaSome @Smooth) ρ ∧
          IsRepresentableWith (HoldsViaSome @Surjective) ρ ∧
          Nonempty (ρ ≅ schemeStackMap e.hom ≫ atlas ≫ α.hom)) ∧
    (∀ (T : Over U) (s : Γ(T.left, ⊤)) (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      ∃ scaled : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X,
        relativeSpecSymmetricAlgebraPullbackHomEquiv M T scaled =
            relativeSpecSymmetricAlgebraPullbackHomEquiv M T c ≫
              Scheme.Modules.globalSectionsSmul _ s ∧
          Nonempty ((quotientAction.m T.left s).obj
              ((atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩) ≅
            (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨scaled.left⟩⟩)) ∧
    (∀ T : Over U, ∃ z₀ : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X,
      relativeSpecSymmetricAlgebraPullbackHomEquiv M T z₀ = 0 ∧
        Nonempty ((quotientAction.zeroSection.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
          (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨z₀.left⟩⟩)) :=
  ⟨atlasFacts_smoothSurjective π source ground hG d quotientAction quotientScale atlas atlasSection α h,
    normalChartScalarPresentation_atlas_scaled π source ground hG d quotientAction quotientScale atlas atlasSection α h,
    normalChartScalarPresentation_atlas_zero π source ground hG d quotientAction quotientScale atlas atlasSection α h⟩

end HodgeAtoms.Stack
