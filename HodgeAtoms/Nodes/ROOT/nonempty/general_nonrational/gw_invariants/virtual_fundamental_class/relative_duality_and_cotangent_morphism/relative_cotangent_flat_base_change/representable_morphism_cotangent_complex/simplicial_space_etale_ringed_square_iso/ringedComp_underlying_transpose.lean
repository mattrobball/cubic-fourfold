module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe w u

section RingedSquareHelper

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
theorem ringedComp_underlying_transpose
    {C₁ C₂ C₃ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂] [Category.{u + 1} C₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R₁ R₂) (ψ : Sheaf.RingedToposMorphism R₂ R₃) :
    let : @BraidedCategory (Sheaf J₁ (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf J₂ (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf J₃ (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let U₁ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₁).functor ⋙
      CommRingObjCat.forget _
    let U₂ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₂).functor ⋙
      CommRingObjCat.forget _
    let U₃ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₃).functor ⋙
      CommRingObjCat.forget _
    (φ.comp ψ).geometric.adj.homEquiv (U₁.obj R₁) (U₃.obj R₃)
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification (φ.comp ψ).geometric).hom.app R₁ ≫
          U₃.map (φ.comp ψ).structureMap) =
      φ.geometric.adj.homEquiv (U₁.obj R₁) (U₂.obj R₂)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification φ.geometric).hom.app R₁ ≫
            U₂.map φ.structureMap) ≫
        φ.geometric.R.map (ψ.geometric.adj.homEquiv (U₂.obj R₂) (U₃.obj R₃)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification ψ.geometric).hom.app R₂ ≫
            U₃.map ψ.structureMap)) := by
  let : @BraidedCategory (Sheaf J₁ (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf J₂ (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf J₃ (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let U₁ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₁).functor ⋙
    CommRingObjCat.forget _
  let U₂ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₂).functor ⋙
    CommRingObjCat.forget _
  let U₃ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₃).functor ⋙
    CommRingObjCat.forget _
  let g₁ := φ.geometric
  let g₂ := ψ.geometric
  let k₁ := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g₁).hom.app R₁ ≫
    U₂.map φ.structureMap
  let k₂ := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g₂).hom.app R₂ ≫
    U₃.map ψ.structureMap
  have hsplit :
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
        (GeometricMorphism.comp g₁ g₂)).hom.app R₁ ≫
        U₃.map (φ.comp ψ).structureMap =
      g₂.L.map k₁ ≫ k₂ := by
    have hnat := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g₂).hom.naturality
      φ.structureMap
    dsimp only [Functor.comp_map] at hnat
    have hcomp_id :
        (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
          (GeometricMorphism.comp g₁ g₂)).hom.app R₁ ≫
          U₃.map ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison g₁ g₂).hom.app R₁) =
        g₂.L.map ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g₁).hom.app R₁) ≫
          (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g₂).hom.app
            ((Sheaf.ringedInverseImage g₁).obj R₁) := by
      have hu₁ : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g₁).hom.app R₁ =
          𝟙 (g₁.L.obj (U₁.obj R₁)) := by
        ext V y; rfl
      have hu₂ : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g₂).hom.app
          ((Sheaf.ringedInverseImage g₁).obj R₁) = 𝟙 _ := by
        ext V y; rfl
      have hu₁₂ : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
          (GeometricMorphism.comp g₁ g₂)).hom.app R₁ = 𝟙 _ := by
        ext V y; rfl
      have hcomp_u : U₃.map ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison g₁ g₂).hom.app R₁) =
          g₂.L.map (𝟙 _) := by
        ext V y; rfl
      rw [hu₁, hu₂, hu₁₂, hcomp_u, Category.id_comp]
      exact (Category.comp_id _).symm
    change (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
      (GeometricMorphism.comp g₁ g₂)).hom.app R₁ ≫
      U₃.map ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison g₁ g₂).hom.app R₁ ≫
        (Sheaf.ringedInverseImage g₂).map φ.structureMap ≫ ψ.structureMap) =
      g₂.L.map k₁ ≫ k₂
    simp only [Functor.map_comp, ← Category.assoc]
    rw [hcomp_id, Category.assoc (g₂.L.map _)]
    erw [← hnat]
    rw [← Category.assoc, ← Category.assoc, ← g₂.L.map_comp]
    rfl
  change ((g₁.adj.comp g₂.adj).homEquiv (U₁.obj R₁) (U₃.obj R₃))
      ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
        (GeometricMorphism.comp g₁ g₂)).hom.app R₁ ≫ U₃.map (φ.comp ψ).structureMap) = _
  rw [hsplit, Adjunction.comp_homEquiv]
  change g₁.adj.homEquiv (U₁.obj R₁) (g₂.R.obj (U₃.obj R₃))
    (g₂.adj.homEquiv (g₁.L.obj (U₁.obj R₁)) (U₃.obj R₃) (g₂.L.map k₁ ≫ k₂)) = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]

end RingedSquareHelper

end HodgeAtoms.Stack
