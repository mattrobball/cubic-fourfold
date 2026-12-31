module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api

/-!
# The components of the cotangent map of a square of ringed topoi

The cotangent map of a square factors through the comparison of the derived with the ordinary
module pullback, followed by a cochain map whose component in degree `-i` is the transpose of the
degree `i` part of the simplicial map.
-/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}

/-- The cotangent map of a square of ringed topoi is the comparison of pullbacks followed by a
cochain map with the expected components. -/
theorem exists_cotangentMap_cochain_components (φ : A ⟶ B) (φ' : A' ⟶ B')
    (g : RingedToposMorphism B B') (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [(modulePullback B B' g).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))] :
    ∃ n : ((modulePullback B B' g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap.{w} φ)).extend ComplexShape.embeddingDownNat) ⟶
          ((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap.{w} φ')).extend ComplexShape.embeddingDownNat,
      ringedToposCotangentMap φ φ' g a comm =
          (ringedToposPullbackCochainComparison B B' g).app
              (cotangentCochainComplexOfSheafMap.{w} φ) ≫ DerivedCategory.Q.map n ∧
        ∀ (i : ℕ) (i' : ℤ) (hi : ComplexShape.embeddingDownNat.f i = i'),
          n.f i' = (modulePullback B B' g).map
              (((AlgebraicTopology.alternatingFaceMapComplex _).obj
                (cotangentSimplicialModuleOfSheafMap.{w} φ)).extendXIso
                  ComplexShape.embeddingDownNat hi).hom ≫
            ((modulePullbackDirectImageAdjunction B B' g).homEquiv _ _).symm
              ((ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
                (op (SimplexCategory.mk i))) ≫
            (((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap.{w} φ')).extendXIso
                ComplexShape.embeddingDownNat hi).inv := by
  let F := modulePullback B B' g
  let adj := modulePullbackDirectImageAdjunction B B' g
  let K₁ := cotangentCochainComplexOfSheafMap.{w} φ
  let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
  let s := cotangentSimplicialModuleOfSheafMap.{w} φ
  let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
  let l : s ⋙ F ⟶ t := ((adj.whiskerRight _).homEquiv s t).symm k
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
  let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map m
  refine ⟨n, ?_, fun i i' hi => ?_⟩
  · have hQh : DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K₁) =
        𝟙 (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁))) :=
      (congrArg DerivedCategory.Qh.map
        (show (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K₁ = 𝟙 _ from rfl)).trans
        (DerivedCategory.Qh.map_id _)
    rw [ringedToposCotangentMap_def, ringedToposPullbackCochainComparison_app]
    dsimp only
    rw [hQh]
    erw [Category.id_comp]
    simp only [Category.assoc]
    repeat erw [Category.assoc]
    rfl
  · have hl : l.app (op (SimplexCategory.mk i)) =
        (adj.homEquiv _ _).symm (k.app (op (SimplexCategory.mk i))) := by
      dsimp only [l]
      rw [Adjunction.homEquiv_counit]
      simp [Adjunction.whiskerRight]
      rfl
    have hE : ((E.app s).hom).f i = 𝟙 _ :=
      AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso_hom_app_f F s i
    let L' := (AlgebraicTopology.alternatingFaceMapComplex _).obj t
    refine Eq.trans ?_ (congrArg (fun z : F.obj (L.X i) ⟶ L'.X i =>
      F.map (L.extendXIso ComplexShape.embeddingDownNat hi).hom ≫ z ≫
        (L'.extendXIso ComplexShape.embeddingDownNat hi).inv) hl)
    dsimp only [n, m, ComplexShape.Embedding.extendFunctor]
    rw [HomologicalComplex.comp_f, HomologicalComplex.mapExtendCanonicalIso_hom_f F L _ hi,
      HomologicalComplex.extendMap_f _ _ hi, Category.assoc, HomologicalComplex.comp_f, hE]
    erw [Category.id_comp]
    change F.map (L.extendXIso ComplexShape.embeddingDownNat hi).hom ≫
      (((F.mapHomologicalComplex _).obj L).extendXIso ComplexShape.embeddingDownNat hi).inv ≫
      (((F.mapHomologicalComplex _).obj L).extendXIso ComplexShape.embeddingDownNat hi).hom ≫
      l.app (op (SimplexCategory.mk i)) ≫ _ = _
    rw [Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
