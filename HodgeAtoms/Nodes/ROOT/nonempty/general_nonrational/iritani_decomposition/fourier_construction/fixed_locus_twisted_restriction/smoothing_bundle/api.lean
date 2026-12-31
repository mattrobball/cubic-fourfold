module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_mono
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.left
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullbackPreservesFiniteLocalGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.FiniteLocallyFree
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFreeFinitePresentation
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.InternalHom
public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "dm" X:arg => schemeStack_isDeligneMumford X
local notation "S" => Spec (CommRingCat.of ℂ)
open TauCeti.SheafOfModules

/-- A kernel of a surjection from pulled back differentials of a smooth
scheme to differentials of another smooth scheme is finite locally free. -/
theorem bigJFixed_differential_kernel {X Y : Scheme.{0}} (i : X ⟶ Y) (p : Y ⟶ S)
    [Smooth p] [Smooth (i ≫ p)] {N : DifferentialStackModules (schemeStack X)}
    (f : N ⟶ (dmModulePullback (schemeStackMap i) (dm Y) (dm X)).obj
      (dmBaseDifferentials (dm Y) (schemeStackMap p)))
    (d : (dmModulePullback (schemeStackMap i) (dm Y) (dm X)).obj
      (dmBaseDifferentials (dm Y) (schemeStackMap p)) ⟶ dmBaseDifferentials (dm X)
        ((schemeStackMap i).vcomp (schemeStackMap p)))
    (w : f ≫ d = 0) (hw : (ShortComplex.mk f d w).ShortExact) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing
      (schemeStack X).toSchPseudofunctor)) N := by
  have flf {U : Scheme.{0}} (q : U ⟶ S) [Smooth q] :
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing
        (schemeStack U).toSchPseudofunctor)) (dmBaseDifferentials (dm U) (schemeStackMap q)) := by
    obtain ⟨a,b,c⟩ := (smoothEtaleCotangentComparison q (dm U) (dm S)).2.1
    have hq := isFiniteLocallyFreeOnSite_of_localGeneratorsData a b c
    have := Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_of_isFiniteLocallyFreeOnSite
      (R := ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))
      (dmBaseDifferentials (dm U) (schemeStackMap q)) hq
    exact ⟨inferInstance, Stacks.SheafOfModules.isFinitePresentation_of_isFiniteLocallyFree (dmBaseDifferentials (dm U) (schemeStackMap q))⟩
  refine finiteLocallyFreeLeftOfShortExactEtale X
    hw (dmModulePullback_isFiniteLocallyFree (schemeStackMap i)
      (dm Y) (dm X) _ (flf p)) ?_
  change SheafOfModules.isFiniteLocallyFree _ (dmBaseDifferentials (dm X)
    ((schemeStackMap i).vcomp (schemeStackMap p)))
  rw [← schemeStackMap_comp_eq]
  exact flf (i ≫ p)

end HodgeAtoms
