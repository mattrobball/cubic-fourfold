module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedTwoMorphism_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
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
theorem ringedSquare_of_transpose_eq
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f₁ f₂ : Sheaf.RingedToposMorphism R S)
    (b : f₁.geometric.R ≅ f₂.geometric.R)
    (h :
      let : @BraidedCategory (Sheaf J (Type w)) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      let : @BraidedCategory (Sheaf K (Type w)) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      let UJ := (Sheaf.sheafCommRingEquivCommRingObj.{w, w} J).functor ⋙
        CommRingObjCat.forget _
      let UK := (Sheaf.sheafCommRingEquivCommRingObj.{w, w} K).functor ⋙
        CommRingObjCat.forget _
      f₂.geometric.adj.homEquiv (UJ.obj R) (UK.obj S)
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification f₂.geometric).hom.app R ≫
          UK.map f₂.structureMap) ≫ b.inv.app (UK.obj S) =
      f₁.geometric.adj.homEquiv (UJ.obj R) (UK.obj S)
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification f₁.geometric).hom.app R ≫
          UK.map f₁.structureMap)) :
    ∃ δ : Sheaf.RingedToposMorphism.Iso f₁ f₂, δ.toGeometricIso.beta = b := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let a : f₁.geometric.L ≅ f₂.geometric.L :=
    ((conjugateIsoEquiv f₁.geometric.adj f₂.geometric.adj).symm b).symm
  let t : GeometricMorphism.Iso f₁.geometric f₂.geometric :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage a
  have hbeta : t.beta = b :=
    (conjugateIsoEquiv f₁.geometric.adj f₂.geometric.adj).apply_symm_apply b
  refine ⟨Sheaf.RingedToposMorphism.Iso.mk t ?_, hbeta⟩
  let UJ := (Sheaf.sheafCommRingEquivCommRingObj.{w, w} J).functor ⋙
    CommRingObjCat.forget _
  let UK := (Sheaf.sheafCommRingEquivCommRingObj.{w, w} K).functor ⋙
    CommRingObjCat.forget _
  have hfaith : ∀ {A B : Sheaf K CommRingCat.{w}} (u v : A ⟶ B),
      UK.map u = UK.map v → u = v := by
    intro A B u v huv
    ext U x
    exact ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom huv) U) x
  apply hfaith
  let u₁ := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification f₁.geometric).hom.app R
  let u₂ := (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification f₂.geometric).hom.app R
  rw [← cancel_epi u₁, Functor.map_comp, ← Category.assoc,
    ringedTwoMorphism_underlying t, Category.assoc]
  apply (f₁.geometric.adj.homEquiv (UJ.obj R) (UK.obj S)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  have huc := NatTrans.congr_app t.unit_compat (UJ.obj R)
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at huc
  have huc' : f₁.geometric.adj.unit.app (UJ.obj R) ≫
      f₁.geometric.R.map (t.alpha.hom.app (UJ.obj R)) =
      f₂.geometric.adj.unit.app (UJ.obj R) ≫ t.beta.inv.app (f₂.geometric.L.obj (UJ.obj R)) := by
    rw [← huc, Category.assoc, Category.assoc, t.beta.hom_inv_id_app]
    exact (congrArg (f₁.geometric.adj.unit.app (UJ.obj R) ≫ ·) (Category.comp_id _)).symm
  rw [huc', Category.assoc, ← t.beta.inv.naturality, ← Category.assoc, ← Adjunction.homEquiv_unit,
    ← Adjunction.homEquiv_unit, hbeta]
  exact h

end RingedSquareHelper

end HodgeAtoms.Stack
