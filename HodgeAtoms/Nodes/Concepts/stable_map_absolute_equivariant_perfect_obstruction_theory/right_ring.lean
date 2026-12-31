module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.cotangentMap_isIso_of_inverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe w


/-- Pasting with the left unitor gives the expected base ring map. -/
theorem towerSquareBaseRing
    {C D E B : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory B]
    {I : GrothendieckTopology C} {J : GrothendieckTopology D} {K : GrothendieckTopology E}
    {M : GrothendieckTopology B} {Z : Sheaf M CommRingCat.{w}}
    {A : Sheaf I CommRingCat.{w}} {P : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
    (t : RingedToposMorphism A P) (d : RingedToposMorphism P R)
    (F : RingedToposMorphism A Z) (p : RingedToposMorphism Z R)
    (e : RingedToposMorphism.Iso (F.comp p) (t.comp d)) :
    (RingedToposMorphism.squareBaseRingMap F (t.comp d) (RingedToposMorphism.id _) p
      (e.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _)))).1 ≫
      (RingedToposMorphism.inverseImageCompositionComparison t.geometric d.geometric).hom.app A ≫
      (ringedInverseImage d.geometric).map t.structureMap =
      (RingedToposMorphism.squareBaseRingMap F d t p e).1 := by
  let g := t.comp d
  let u := ringedToposIsoSymm (RingedToposMorphism.leftUnitor g)
  let h : RingedToposMorphism A ((ringedInverseImage g.geometric).obj A) :=
    ⟨g.geometric, 𝟙 _⟩
  let v := ringedToposIsoSymm (RingedToposMorphism.leftUnitor h)
  have cancel :
      (RingedToposMorphism.inverseImageTwoMorphismComparison u.toGeometricIso).hom.app A ≫
        (RingedToposMorphism.inverseImageCompositionComparison
          (RingedToposMorphism.id A).geometric g.geometric).hom.app A ≫
        (ringedInverseImage g.geometric).map (RingedToposMorphism.id A).structureMap = 𝟙 _ := by
    have w := v.structureMap_compat
    change (RingedToposMorphism.inverseImageTwoMorphismComparison v.toGeometricIso).hom.app A ≫
        (RingedToposMorphism.inverseImageCompositionComparison
          (RingedToposMorphism.id A).geometric h.geometric).hom.app A ≫
        (ringedInverseImage h.geometric).map (RingedToposMorphism.id A).structureMap ≫
          𝟙 _ = 𝟙 _ at w
    rw [Category.comp_id] at w
    unfold v at w
    unfold u
    rw [ringedToposIsoSymm_toGeometricIso] at w ⊢
    exact w
  have trans : RingedToposMorphism.inverseImageTwoMorphismComparison (e.trans u).toGeometricIso =
      RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso ≪≫
        RingedToposMorphism.inverseImageTwoMorphismComparison u.toGeometricIso :=
    RingedToposMorphism.twoMorphismComparisonFunctoriality.2 _ _ _ e.toGeometricIso u.toGeometricIso
  rw [RingedToposMorphism.squareBaseRingMap_val, RingedToposMorphism.squareBaseRingMap_val,
    trans, Iso.trans_hom, NatTrans.comp_app]
  have finish {L M N O Q W : Sheaf K CommRingCat.{w}} (x : L ⟶ M) (y : M ⟶ N)
      (z : N ⟶ O) (a : O ⟶ Q) (b : Q ⟶ N) (r : N ⟶ W)
      (hz : z ≫ a ≫ b = 𝟙 _) :
      (x ≫ (y ≫ z) ≫ a ≫ b) ≫ r = x ≫ y ≫ r := by
    rw [Category.assoc y z, hz, Category.comp_id, Category.assoc]
  exact finish _ _ _ _ _ _ cancel

end HodgeAtoms.Stack
