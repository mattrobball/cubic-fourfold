module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.cotangentMap_isIso_of_inverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_identity
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_simplicial
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe u
open PresheafCotangent


/-- A polynomial model for identity-site change, with the formula on generators. -/
theorem towerRelativeIdentityLift {E : Type u} [SmallCategory E]
    {J : GrothendieckTopology E} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    (a : A ⟶ P) (b : P ⟶ R)
    :
    ∃ (u₀ : presheafCotangentAugmentedStages (a.hom ≫ b.hom) ⟶
      presheafCotangentAugmentedStages b.hom ⋙ Over.post (Under.map a.hom))
      (v : presheafCotangentSimplicialModule (a.hom ≫ b.hom) ⟶
        presheafCotangentSimplicialModule b.hom),
      (∀ n U x, (v.app n).app U
        (generator ((presheafCotangentAugmentedStages (a.hom ≫ b.hom)).obj n) U x) =
        generator ((presheafCotangentAugmentedStages b.hom).obj n) U
          ((u₀.app n).left.right.app U x)) ∧
      cotangentIdentityChange (a ≫ b) b a rfl =
        DerivedCategory.Q.map ((towerCochainFunctor R).map v) := by
  let e := RingedToposMorphism.id R
  let i := RingedToposMorphism.inverseImageIdentityComparison J
  let d : (ringedInverseImage e.geometric).obj A ⟶ P := i.hom.app A ≫ a
  have hd : (ringedInverseImage e.geometric).map (a ≫ b) ≫ e.structureMap = d ≫ b := by
    change (ringedInverseImage (GeometricMorphism.id J)).map (a ≫ b) ≫ i.hom.app R =
      (i.hom.app A ≫ a) ≫ b
    rw [Category.assoc]
    exact i.hom.naturality _
  obtain ⟨f, v, hv, hj⟩ := towerRelativeIdentitySimplicial a b hd
  refine ⟨f, v, hv, ?_⟩
  have h := towerIdentityTransfer (a ≫ b) b d hd
  let L := AlgebraicTopology.alternatingFaceMapComplex (SheafOfModules.{u} (ringCatSheaf R)) ⋙
    ComplexShape.embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q
  exact h.trans (congrArg (fun z => L.map z) hj)

end HodgeAtoms.Stack
