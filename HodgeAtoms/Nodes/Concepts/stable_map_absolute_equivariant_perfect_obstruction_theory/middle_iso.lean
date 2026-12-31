module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.cotangentMap_isIso_of_inverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe w

/-- Changing the source ring by an isomorphism gives the cotangent
isomorphism induced by this change over the identity ringed topos. -/
def cotangentTowerBaseChangeIso {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} {A A' R : Sheaf J CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (s : A ⟶ R) (s' : A' ⟶ R) (a : A ≅ A') (h : a.hom ≫ s' = s) :
    DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} s) ≅
      DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} s') := by
  let g := RingedToposMorphism.id R
  let i := RingedToposMorphism.inverseImageIdentityComparison J
  let b : (ringedInverseImage g.geometric).obj A ⟶ A' := i.hom.app A ≫ a.hom
  have hc : (ringedInverseImage g.geometric).map s ≫ g.structureMap = b ≫ s' := by
    change (ringedInverseImage (GeometricMorphism.id J)).map s ≫ i.hom.app R =
      (i.hom.app A ≫ a.hom) ≫ s'
    rw [Category.assoc, h]
    exact i.hom.naturality s
  have hg : IsIso g.structureMap := (i.app R).isIso_hom
  have hb : IsIso b := ((i.app A) ≪≫ a).isIso_hom
  have hm := cotangentMap_isIso_of_inverseImage s s' g b hc
  let em := asIso (ringedToposCotangentMap s s' g b hc)
  have hI := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R) g
  letI := hI.choose
  letI := hI.choose_spec
  exact ((totalPullbackIdentityComparison.{w} R).app _).symm ≪≫ em

variable {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {I : GrothendieckTopology C} {J : GrothendieckTopology D} {K : GrothendieckTopology E}
  {A : Sheaf I CommRingCat.{w}} {P : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  (t : RingedToposMorphism A P) (d : RingedToposMorphism P R)

/-- The inverse image composition isomorphism transports the ordinary
cotangent of the product of the structure maps to the composite topos cotangent. -/
def cotangentTowerBaseIso :
    DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w}
      ((ringedInverseImage d.geometric).map t.structureMap ≫ d.structureMap)) ≅
    ringedToposCotangentComplex.{w} (t.comp d) := by
  let i := RingedToposMorphism.inverseImageCompositionComparison t.geometric d.geometric
  exact cotangentTowerBaseChangeIso _ (t.comp d).structureMap (i.app A).symm (by
    change i.inv.app A ≫ i.hom.app A ≫ _ ≫ _ = _
    simp)

/-- A quasi-isomorphism from the tower middle term to the ordinary
composite induces the middle comparison on ringed topoi. -/
def cotangentTowerMiddleIso :
    let a := (ringedInverseImage d.geometric).map t.structureMap
    let b := d.structureMap
    ∀ (c : towerStages a.hom b.hom ⋙ towerRightAug a.hom b.hom ⟶
        presheafCotangentAugmentedStages (a.hom ≫ b.hom)),
      QuasiIso (towerMiddleCochainMap a b c) →
        (DerivedCategory.Q.obj (cotangentTowerRow.{w} a b).X₂ ≅
          ringedToposCotangentComplex.{w} (t.comp d)) := by
  intro a b c hc
  exact asIso (DerivedCategory.Q.map (towerMiddleCochainMap a b c)) ≪≫ cotangentTowerBaseIso t d

end HodgeAtoms.Stack
