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

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

unseal dmModulePullback in
/-- The module pullback adjunction of a morphism of Deligne-Mumford stacks is
the ringed-topos module pullback adjunction of the induced morphism. -/
theorem dmModulePullbackAdj_eq_sheaf {Y Z : StackInGroupoids.{u}}
    (g0 : StackInGroupoids.Hom Y Z) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) :
    dmModulePullbackAdj g0 hZ hY =
      @id (dmModulePullback g0 hZ hY ⊣
          Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g0 hZ hY))
        (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g0 hZ hY)) := by
  delta dmModulePullbackAdj
  exact Eq.refl _

/-- The comparison of absolute étale presentations over schemes respects the
cotangent augmentations, even for a nonflat map of source stacks. -/
theorem dmCotangentToDifferentials_square
    {S T : Scheme.{u}} (X : StackOver S) (F : StackOver T)
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F.X)
    (i : StackInGroupoids.Hom F.X X.X) (b : StackInGroupoids.Hom (schemeStack T) (schemeStack S))
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := F.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (i.vcomp X.toBase) (F.toBase.vcomp b))
    (A : RelativeDmCotangentPresentation X.toBase) (C : RelativeDmCotangentPresentation F.toBase) :
    let hS := schemeStack_isDeligneMumford S
    let hT := schemeStack_isDeligneMumford T
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hT.isAlgebraicStack
      X.toBase F.toBase i b cell A C).val
    ∃ d : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX X.toBase) ⟶
        dmBaseDifferentials hF F.toBase,
      DmRelativeDifferentialOnSections hS hX hT hF X.toBase F.toBase i d ∧
      δ ≫ dmCotangentToDifferentials (X := F) hF C =
        (dmStackDerivedPullback i hX hF).map (dmCotangentToDifferentials (X := X) hX A) ≫
          dmDegreeZeroPullback i hX hF (dmBaseDifferentials hX X.toBase) ≫
          (DerivedCategory.singleFunctor (DifferentialStackModules F.X) 0).map d := by
  intro hS hT δ
  let x := inducedEtaleRingedToposMorphism X.toBase hS hX
  let y := inducedEtaleRingedToposMorphism F.toBase hT hF
  let g := inducedEtaleRingedToposMorphism i hX hF
  let f := inducedEtaleRingedToposMorphism b hS hT
  let e := (ringedToposIsoSymm (etaleRingedToposCompositionIso X.toBase i hS hX hF)).trans
    ((etaleRingedToposTwoCellIso hS hF cell).trans (etaleRingedToposCompositionIso b F.toBase hS hT hF))
  let a := Sheaf.RingedToposMorphism.squareBaseRingMap x y f g e
  obtain ⟨t, ht, hd⟩ := exists_ringedToposCotangentDifferential x.structureMap y.structureMap g a.1 a.2
  let d := ((dmModulePullbackAdj i hX hF).homEquiv _ _).symm t
  refine ⟨d, ?_, ?_⟩
  · apply (dmRelativeDifferentialOnSections_iff hS hX hT hF X.toBase F.toBase i d).mpr
    dsimp only [d]
    rw [Equiv.apply_symm_apply]
    exact hd
  have hs := dmCotangentPresentationIso_descent hX hS hF hT cell A C
  rw [ringedToposCotangentBaseChange_def] at hs
  have hau := ringedToposCotangentMap_augmentation_of_differential x.structureMap y.structureMap
    g a.1 a.2 t ht
  have hx := (cotangentDegreeZeroAugmentation_existsUnique x.structureMap).choose_spec.2.2 _
    (cotangentDegreeZeroAugmentation_map_exists x.structureMap).choose_spec
  have hy := (cotangentDegreeZeroAugmentation_existsUnique y.structureMap).choose_spec.2.2 _
    (cotangentDegreeZeroAugmentation_map_exists y.structureMap).choose_spec
  have hadj := dmModulePullbackAdj_eq_sheaf i hX hF
  let P := dmStackDerivedPullback i hX hF
  let v := dmCotangentPresentationIso hX hS X.toBase A
  haveI : IsIso (P.map v.hom) := inferInstance
  apply (cancel_epi (P.map v.hom)).mp
  dsimp only [dmCotangentToDifferentials, d]
  rw [hadj, hx, hy]
  simp only [P, v, δ, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.id_comp,
    ← Category.assoc]
  simp only [← Category.assoc] at hs hau
  rw [hs]
  simp only [dmStackDerivedPullback_eq]
  simp only [x, y, g, a, e, f, hS, hT]
  simp only [x, y, g, a, e, f, hS, hT] at hau
  delta dmDegreeZeroPullback dmBaseDifferentials dmModulePullback dmDegreeZero
    DifferentialStackModules
  exact hau.symm

end HodgeAtoms
