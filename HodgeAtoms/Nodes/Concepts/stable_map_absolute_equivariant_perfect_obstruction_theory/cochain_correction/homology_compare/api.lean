module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison.api

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] dmModulePullback_additive
local notation "ccShape" => ComplexShape.up ℤ

/-- Paste the square of a derived map on cohomology with its computation on complexes. -/
theorem homologyComparisonPaste {D E : Type*} [Category* D] [Category* E] (H : D ⥤ E)
    {M N U V : D} {M' N' U' V' : E} (α : M ⟶ N) (β : U ⟶ V) (p : M ⟶ U) (q : N ⟶ V)
    (l : M' ⟶ N') (i : M' ⟶ H.obj M) (j : N' ⟶ H.obj N)
    (f : H.obj U ⟶ U') (g : H.obj V ⟶ V') (k : U' ⟶ V') (r : M' ⟶ U') (s : N' ⟶ V')
    (hl : l ≫ j = i ≫ H.map α) (hα : α ≫ q = p ≫ β)
    (hk : H.map β ≫ g = f ≫ k)
    (hi : i ≫ H.map p ≫ f = r) (hj : j ≫ H.map q ≫ g = s) :
    l ≫ s = r ≫ k := by
  rw [← hj, ← hi, reassoc_of% hl, ← H.map_comp_assoc, hα, H.map_comp_assoc, hk]
  simp only [Category.assoc]

unseal dmModulePullback in
/-- A derived map computed by a map of complexes induces on each cohomology sheaf the map given
by that map of complexes. -/
theorem inducedLinearization_homologyMap {X Y : StackInGroupoids.{u}}
    (p a : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (J : CochainComplex (DifferentialStackModules X) ℤ)
    (α : (dmStackDerivedPullback p hX hY).obj (DerivedCategory.Q.obj J) ⟶
      (dmStackDerivedPullback a hX hY).obj (DerivedCategory.Q.obj J))
    (m : ((dmModulePullback p hX hY).mapHomologicalComplex ccShape).obj J ⟶
      ((dmModulePullback a hX hY).mapHomologicalComplex ccShape).obj J)
    (hα : α ≫ (dmCochainPullbackComparison a hX hY).app J =
      (dmCochainPullbackComparison p hX hY).app J ≫ DerivedCategory.Q.map m)
    (n : ℤ)
    (l : (dmModulePullback p hX hY).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj
            (DerivedCategory.Q.obj J)) ⟶
        (dmModulePullback a hX hY).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj
            (DerivedCategory.Q.obj J)))
    (hl : IsInducedCohomologyLinearization p a hX hY (DerivedCategory.Q.obj J) α n l) :
    ∃ (_ : (dmModulePullback p hX hY).PreservesHomology)
      (_ : (dmModulePullback a hX hY).PreservesHomology),
      l ≫ (dmModulePullback a hX hY).map
          ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).hom.app J) ≫
        ((J.sc n).mapHomologyIso (dmModulePullback a hX hY)).inv =
      (dmModulePullback p hX hY).map
          ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).hom.app J) ≫
        ((J.sc n).mapHomologyIso (dmModulePullback p hX hY)).inv ≫
          HomologicalComplex.homologyMap m n := by
  obtain ⟨ep, ea, hep, hea, hsq⟩ := hl
  obtain ⟨hp, hp'⟩ := IsDerivedPullbackHomologyComparison.exists _ n _ hep
  obtain ⟨ha, ha'⟩ := IsDerivedPullbackHomologyComparison.exists _ n _ hea
  refine ⟨hp, ha, ?_⟩
  exact (homologyComparisonPaste
    (DerivedCategory.homologyFunctor (DifferentialStackModules Y) n) α (DerivedCategory.Q.map m)
    ((dmCochainPullbackComparison p hX hY).app J) ((dmCochainPullbackComparison a hX hY).app J)
    l (ep.hom.app _) (ea.hom.app _) _ _ (HomologicalComplex.homologyMap m n) _ _ hsq hα
    ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules Y) n).hom.naturality m)
    (hp' J) (ha' J)).trans (Category.assoc _ _ _)

unseal dmModulePullback in
/-- If ordinary pullback along a map is exact, then the derived pullback along it computes
cohomology by ordinary pullback, naturally. -/
theorem dmDerivedPullback_homologyIso {X Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hl : PreservesFiniteLimits (dmModulePullback p hX hY))
    (hr : PreservesFiniteColimits (dmModulePullback p hX hY)) (n : ℤ) :
    Nonempty (DerivedCategory.homologyFunctor (DifferentialStackModules X) n ⋙
        dmModulePullback p hX hY ≅
      dmStackDerivedPullback p hX hY ⋙
        DerivedCategory.homologyFunctor (DifferentialStackModules Y) n) := by
  have hl' : PreservesFiniteLimits (Sheaf.modulePullback
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism p hX hY)) := hl
  have hr' : PreservesFiniteColimits (Sheaf.modulePullback
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism p hX hY)) := hr
  obtain ⟨e, _⟩ := exact_pullback_homology_comparison (inducedEtaleRingedToposMorphism p hX hY) n
  exact ⟨e⟩

end HodgeAtoms
