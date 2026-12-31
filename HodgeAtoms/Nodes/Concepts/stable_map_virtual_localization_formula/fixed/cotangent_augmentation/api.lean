module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.presentation_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_map_homology_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_differential_of_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.differentials.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le

/-!
# Augmentation of a cotangent complex to its differentials, for any base

For a morphism of Deligne–Mumford stacks with a cotangent presentation there is one augmentation to
the relative differentials that is compatible with all squares to stacks over schemes.
-/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Let `g : F ⟶ B` be a morphism of Deligne–Mumford stacks with a cotangent presentation. There is
an augmentation `κ` of its cotangent complex to its relative differentials such that, for every
square from `g` to a stack over a scheme, the comparison of cotangent complexes followed by `κ` is
the pullback of the augmentation followed by the map of differentials. If the comparison is an
isomorphism, so is the map of differentials. -/
theorem exists_cotangentAugmentation {F B : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hB : IsDeligneMumford B) (g : StackInGroupoids.Hom F B)
    (C : RelativeDmCotangentPresentation g) :
    ∃ κ : C.cotangentObject hF hB.isAlgebraicStack ⟶
        dmDegreeZero (sheafDifferentialPair (inducedEtaleRingedToposMorphism g hB hF).structureMap).1,
      ∀ {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
        (i : StackInGroupoids.Hom F X.X) (b : StackInGroupoids.Hom B (schemeStack S))
        (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := F.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
          (i.vcomp X.toBase) (g.vcomp b))
        (A : RelativeDmCotangentPresentation X.toBase),
        ∃ d : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX X.toBase) ⟶
            (sheafDifferentialPair (inducedEtaleRingedToposMorphism g hB hF).structureMap).1,
          DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX hB hF X.toBase g i d ∧
          (RelativeDmCotangentDescent hX hF (schemeStack_isDeligneMumford S).isAlgebraicStack
              hB.isAlgebraicStack X.toBase g i b cell A C).val ≫ κ =
            (dmStackDerivedPullback i hX hF).map (dmCotangentToDifferentials (X := X) hX A) ≫
              dmDegreeZeroPullback i hX hF (dmBaseDifferentials hX X.toBase) ≫
              (DerivedCategory.singleFunctor (DifferentialStackModules F) 0).map d ∧
          (IsIso (RelativeDmCotangentDescent hX hF (schemeStack_isDeligneMumford S).isAlgebraicStack
              hB.isAlgebraicStack X.toBase g i b cell A C).val → IsIso d) := by
  let y := inducedEtaleRingedToposMorphism g hB hF
  refine ⟨(dmCotangentPresentationIso hF hB g C).inv ≫
    DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_map_exists y.structureMap).choose, ?_⟩
  intro S X hX i b cell A
  let hS := schemeStack_isDeligneMumford S
  let x := inducedEtaleRingedToposMorphism X.toBase hS hX
  let G := inducedEtaleRingedToposMorphism i hX hF
  let f := inducedEtaleRingedToposMorphism b hS hB
  let e := (ringedToposIsoSymm (etaleRingedToposCompositionIso X.toBase i hS hX hF)).trans
    ((etaleRingedToposTwoCellIso hS hF cell).trans (etaleRingedToposCompositionIso b g hS hB hF))
  let a := Sheaf.RingedToposMorphism.squareBaseRingMap x y f G e
  obtain ⟨t, ht, hd⟩ := exists_ringedToposCotangentDifferential x.structureMap y.structureMap G a.1 a.2
  let d := ((dmModulePullbackAdj i hX hF).homEquiv _ _).symm t
  have hsq : (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hB.isAlgebraicStack X.toBase g i b
      cell A C).val ≫ (dmCotangentPresentationIso hF hB g C).inv ≫
        DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_map_exists y.structureMap).choose =
      (dmStackDerivedPullback i hX hF).map (dmCotangentToDifferentials (X := X) hX A) ≫
        dmDegreeZeroPullback i hX hF (dmBaseDifferentials hX X.toBase) ≫
        (DerivedCategory.singleFunctor (DifferentialStackModules F) 0).map d := by
    have hs := dmCotangentPresentationIso_descent hX hS hF hB cell A C
    rw [ringedToposCotangentBaseChange_def] at hs
    have hau := ringedToposCotangentMap_augmentation_of_differential x.structureMap y.structureMap
      G a.1 a.2 t ht
    have hx := (cotangentDegreeZeroAugmentation_existsUnique x.structureMap).choose_spec.2.2 _
      (cotangentDegreeZeroAugmentation_map_exists x.structureMap).choose_spec
    have hy := (cotangentDegreeZeroAugmentation_existsUnique y.structureMap).choose_spec.2.2 _
      (cotangentDegreeZeroAugmentation_map_exists y.structureMap).choose_spec
    have hadj := dmModulePullbackAdj_eq_sheaf i hX hF
    let P := dmStackDerivedPullback i hX hF
    let v := dmCotangentPresentationIso hX hS X.toBase A
    have : IsIso (P.map v.hom) := inferInstance
    apply (cancel_epi (P.map v.hom)).mp
    dsimp only [dmCotangentToDifferentials, d]
    rw [hadj, hx, hy]
    simp only [P, v, ← Functor.map_comp, Iso.hom_inv_id, Category.id_comp,
      ← Category.assoc]
    simp only [← Category.assoc] at hs hau
    rw [hs]
    simp only [dmStackDerivedPullback_eq]
    simp only [x, y, G, a, e, f, hS]
    simp only [x, y, G, a, e, f, hS] at hau
    delta dmDegreeZeroPullback dmBaseDifferentials dmModulePullback dmDegreeZero
      DifferentialStackModules
    exact hau.symm
  refine ⟨d, ?_, hsq, fun hδ => ?_⟩
  · apply (dmRelativeDifferentialOnSections_iff hS hX hB hF X.toBase g i d).mpr
    dsimp only [d]
    rw [Equiv.apply_symm_apply]
    exact hd
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules F) 0
  have h₁ : IsIso (H.map ((dmCotangentPresentationIso hF hB g C).inv ≫
      DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_map_exists y.structureMap).choose)) := by
    have : IsIso (H.map (DerivedCategory.Q.map
        (cotangentDegreeZeroAugmentation_map_exists y.structureMap).choose)) :=
      cotangentDegreeZeroAugmentation_homology_iso y.structureMap
        (cotangentDegreeZeroAugmentation_map_exists y.structureMap).choose
        (cotangentDegreeZeroAugmentation_map_exists y.structureMap).choose_spec
    rw [Functor.map_comp]
    infer_instance
  have h₂ : IsIso (H.map ((dmStackDerivedPullback i hX hF).map
      (dmCotangentToDifferentials (X := X) hX A))) :=
    isIso_homologyFunctor_zero_dmStackDerivedPullback_map i hX hF
      (relativeDmCotangent_isLE A hX hS.isAlgebraicStack) (by infer_instance) _
      (isIso_homologyFunctor_zero_dmCotangentToDifferentials (X := X) hX A)
  have h₃ : IsIso (H.map (dmDegreeZeroPullback i hX hF (dmBaseDifferentials hX X.toBase))) :=
    isIso_homologyFunctor_zero_dmDegreeZeroPullback i hX hF _
  have h₅ : IsIso (H.map ((dmStackDerivedPullback i hX hF).map
      (dmCotangentToDifferentials (X := X) hX A)) ≫
      H.map (dmDegreeZeroPullback i hX hF (dmBaseDifferentials hX X.toBase)) ≫
      H.map ((DerivedCategory.singleFunctor (DifferentialStackModules F) 0).map d)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← hsq, Functor.map_comp]
    infer_instance
  have h₆ := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₂ h₅
  have h₇ := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₃ h₆
  exact (NatIso.isIso_map_iff
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules F) 0) d).mp h₇

end HodgeAtoms
