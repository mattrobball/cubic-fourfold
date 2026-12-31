module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_quasi
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_left
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_right
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {U V T : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
  (t : U ⟶ V) (d : T ⟶ U)

/-- The middle polynomial tower term identifies with the composite cotangent complex, intertwining the pullback comparison and the base change along a square through the composite. -/
theorem cotangentTowerMiddleComparison_of_squares
    {Z : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (F : Z ⟶ V) (p : T ⟶ Z)
    (e : RingedToposMorphism.Iso ((Ringed F).comp (Ringed p)) ((Ringed t).comp (Ringed d))) :
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    ∀ (r : (cotangentTowerRow.{u+1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u+1} b)
      (ζ : (ringedToposTotalLeftPullback _ _ (Ringed d)).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{u+1} (Ringed t).structureMap)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{u+1} a b).X₁),
      IsCotangentTowerComparison.{u+1} a b r →
      IsCotangentTowerPullbackDerivedMap.{u+1} (Ringed t).structureMap (Ringed d) ζ →
      let row := cotangentTowerRow.{u+1} a b
      ∃ l : DerivedCategory.Q.obj row.X₂ ≅ ringedToposCotangentComplex.{u+1} ((Ringed t).comp (Ringed d)),
        ζ ≫ DerivedCategory.Q.map row.f ≫ l.hom = cechCompositeCotangentMap t d ∧
        ringedToposCotangentBaseChange.{u+1} (Ringed F) ((Ringed t).comp (Ringed d))
          (RingedToposMorphism.id _) (Ringed p)
          (e.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) ≫
            l.inv ≫ DerivedCategory.Q.map row.g ≫ DerivedCategory.Q.map r =
          ringedToposCotangentBaseChange.{u+1} (Ringed F) (Ringed d) (Ringed t) (Ringed p) e := by
  intro a b r ζ hr hζ row
  obtain ⟨c⟩ := towerMiddleAugmentedMap a.hom b.hom
  have hc := towerMiddleCochainMap_quasiIso t d c
  let l := cotangentTowerMiddleIso (Ringed t) (Ringed d) c hc
  obtain ⟨ψ, hψ, hbc⟩ := towerMiddleRightSquare t d F p e c r hr
  refine ⟨l, ?_, ?_⟩
  · let i := RingedToposMorphism.inverseImageCompositionComparison
      (Ringed t).geometric (Ringed d).geometric
    have h : i.inv.app _ ≫ ((Ringed t).comp (Ringed d)).structureMap = a ≫ b := by
      change i.inv.app _ ≫ i.hom.app _ ≫ a ≫ b = _
      simp
    have hl := towerMiddleLeftSquare t d ((Ringed t).comp (Ringed d)).structureMap
      (i.app _).symm h c ζ hζ
    unfold l cotangentTowerMiddleIso
    dsimp only [Iso.trans_hom, asIso_hom]
    exact hl
  · have hw : l.hom ≫ ψ = DerivedCategory.Q.map row.g ≫ DerivedCategory.Q.map r := by
      change (DerivedCategory.Q.map (towerMiddleCochainMap a b c) ≫
        (cotangentTowerBaseIso (Ringed t) (Ringed d)).hom) ≫ ψ = _
      rw [Category.assoc]
      exact hψ
    rw [← hw, l.inv_hom_id_assoc]
    exact hbc

end HodgeAtoms.Stack
