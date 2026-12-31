module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

private theorem affineObstruction_eq_app {Y Z : StackInGroupoids.{u}}
    {f g : StackInGroupoids.Hom Y Z} (h : f = g) (hZ : IsDeligneMumford Z)
    (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)]
    (E : DerivedCategory (DifferentialStackModules Z)) :
    (dmStackDerivedPullbackEqualityAppIso f g h hZ hY E).hom =
      (dmEtaleDerivedTwoMorphism hZ hY (eqToIso h)).hom.app E := by
  subst h
  rw [dmStackDerivedPullbackEqualityAppIso_rfl]
  exact (dmEtaleDerivedTwoMorphism_refl_app hZ hY f E).symm

/-- Pulling back along a factorisation of a section agrees with the section
isomorphism, under the composite and two-cell comparisons. -/
public theorem affineObstruction_section_comp
    {U T Z : StackInGroupoids.{u}} (hU : IsDeligneMumford U) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules U)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules T)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)]
    {i : U.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {a : T.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {d : Z.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {s : U.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {g : U.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    (ha : i ≫ a = 𝟙 _) (e : s ≫ d ≅ i) (j : g ≅ 𝟙 _)
    (L : DerivedCategory (DifferentialStackModules U)) :
    ∃ (α : s ≫ d ≫ a ≅ g)
      (E : dmStackDerivedPullback i hT hU ≅ dmStackDerivedPullback d hT hZ ⋙ dmStackDerivedPullback s hZ hU),
      (dmEtaleDerivedTwoMorphism hU hU α.symm).hom.app L ≫
        (dmDerivedPullbackCompIso (d ≫ a) s hU hZ hU).hom.app L ≫
        (dmStackDerivedPullback s hZ hU).map ((dmDerivedPullbackCompIso a d hU hT hZ).hom.app L) =
      (dmEtaleDerivedTwoMorphism hU hU j).hom.app L ≫
        (dmDerivedPullbackIdentityIso U hU).hom.app L ≫
        (dmDerivedPullbackSectionIso hU hT (d := i) (g := a) ha L).inv ≫
        E.hom.app ((dmStackDerivedPullback a hU hT).obj L) := by
  refine ⟨(j ≪≫ (eqToIso ha).symm ≪≫ Bicategory.whiskerRightIso e.symm a ≪≫ (α_ s d a)).symm,
    dmEtaleDerivedTwoMorphism hT hU e.symm ≪≫ dmDerivedPullbackCompIso d s hT hZ hU, ?_⟩
  have hh := dmDerivedPullbackSectionIso_hom hU hT (d := i) (g := a) ha L
  rw [affineObstruction_eq_app] at hh
  have hh' := congrArg (fun k => (dmEtaleDerivedTwoMorphism hU hU (eqToIso ha).symm).hom.app L ≫
    k ≫ (dmDerivedPullbackSectionIso hU hT (d := i) (g := a) ha L).inv) hh
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh'
  rw [← Category.assoc _ ((dmEtaleDerivedTwoMorphism hU hU (eqToIso ha)).hom.app L),
    ← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id, dmEtaleDerivedTwoMorphism_refl_app,
    Category.id_comp] at hh'
  simp only [show ∀ x : g ≅ s ≫ d ≫ a, x.symm.symm = x from fun _ => rfl, Iso.trans_hom, NatTrans.comp_app,
    dmEtaleDerivedTwoMorphism_trans_app, Category.assoc]
  rw [dmDerivedPullbackCompIso_assoc_app, ← Category.assoc
    ((dmEtaleDerivedTwoMorphism hU hU (Bicategory.whiskerRightIso e.symm a)).hom.app L),
    dmDerivedPullbackCompIso_whiskerRight_app, Category.assoc,
    ← Category.assoc ((dmEtaleDerivedTwoMorphism hU hU (eqToIso ha).symm).hom.app L), hh',
    Category.assoc]

end HodgeAtoms.Stack
