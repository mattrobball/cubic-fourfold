module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.cotangentMap_isIso_of_inverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe w

/-- Change the base while retaining the same ringed site and the same target ring. -/
def cotangentIdentityChange {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} {A A' R : Sheaf J CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (s : A ⟶ R) (s' : A' ⟶ R) (a : A ⟶ A') (h : a ≫ s' = s) :
    DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} s) ⟶
      DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} s') := by
  let g := RingedToposMorphism.id R
  let i := RingedToposMorphism.inverseImageIdentityComparison J
  let b : (ringedInverseImage g.geometric).obj A ⟶ A' := i.hom.app A ≫ a
  have hc : (ringedInverseImage g.geometric).map s ≫ g.structureMap = b ≫ s' := by
    change (ringedInverseImage (GeometricMorphism.id J)).map s ≫ i.hom.app R =
      (i.hom.app A ≫ a) ≫ s'
    rw [Category.assoc, h]
    exact i.hom.naturality s
  have hI := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R) g
  letI := hI.choose
  letI := hI.choose_spec
  exact (totalPullbackIdentityComparison.{w} R).inv.app _ ≫ ringedToposCotangentMap s s' g b hc

variable {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {I : GrothendieckTopology C} {J : GrothendieckTopology D} {K : GrothendieckTopology E}
  {A : Sheaf I CommRingCat.{w}} {P : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  (t : RingedToposMorphism A P) (d : RingedToposMorphism P R)

/-- The tower base isomorphism is the change along the inverse image composition comparison. -/
theorem cotangentIdentityChange_iso :
    let i := RingedToposMorphism.inverseImageCompositionComparison t.geometric d.geometric
    let a := (ringedInverseImage d.geometric).map t.structureMap
    ∀ h : i.inv.app A ≫ (t.comp d).structureMap = a ≫ d.structureMap,
    (cotangentTowerBaseIso t d).hom =
      cotangentIdentityChange (a ≫ d.structureMap) (t.comp d).structureMap (i.inv.app A) h := by
  intro i a h
  rfl

end HodgeAtoms.Stack
