module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.flat_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.ranked_module_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Let `G` be a complex of two vector bundles of ranks `r₁` and `r₀` in degrees `-1` and `0` on the
small etale site of a stack. The stalk of its derived pullback along any morphism of ringed topoi is
a complex of free modules of ranks `r₁` and `r₀` in degrees `-1` and `0`. -/
theorem exists_stalk_pullback_of_ranks
    {X : StackInGroupoids.{u}} {D : Type (u + 1)} [SmallCategory.{u + 1} D]
    {Ktop : GrothendieckTopology D}
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify Ktop AddCommGrpCat.{u + 1}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (S : Sheaf Ktop CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
    (q : Ktop.Point)
    [HasDerivedCategory.{u + 1}
      (ModuleCat.{u + 1} ((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj))]
    (G : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ℤ)
    (hGE : G.IsStrictlyGE (-1)) (hLE : G.IsStrictlyLE 0)
    (f₁ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (G.X (-1)))
    (f₀ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (G.X 0)) (r₁ r₀ : ℕ)
    (h₁ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj (G.X (-1))) r₁)
    (h₀ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj (G.X 0)) r₀) :
    ∃ F : CochainComplex
        (ModuleCat.{u + 1} ((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)) ℤ,
      Nonempty (F.X (-1) ≅ ModuleCat.of _ (ULift.{u + 1} (Fin r₁) →
        (q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)) ∧
      Nonempty (F.X 0 ≅ ModuleCat.of _ (ULift.{u + 1} (Fin r₀) →
        (q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)) ∧
      (∀ i, i ≠ -1 → i ≠ 0 → IsZero (F.X i)) ∧
      Nonempty ((Stacks.derivedModuleFiber q S).obj
        ((Sheaf.ringedToposTotalLeftPullback _ S φ).obj (DerivedCategory.Q.obj G)) ≅
          DerivedCategory.Q.obj F) := by
  have hz : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (G.X i) := by
    intro i h h'
    rcases lt_or_gt_of_ne h with h | h
    · exact G.isZero_of_isStrictlyGE (-1) i h
    · exact G.isZero_of_isStrictlyLE 0 i (by omega)
  have hflat : ∀ i, _root_.Flat.{u + 1} (structureSheafCommRing X.toSchPseudofunctor) (G.X i) := by
    intro i
    by_cases h : i = -1
    · subst h; exact Sheaf.isFiniteLocallyFree_flat.{u + 1} _ _ f₁
    by_cases h' : i = 0
    · subst h'; exact Sheaf.isFiniteLocallyFree_flat.{u + 1} _ _ f₀
    exact Sheaf.isZero_flat.{u + 1} _ _ (hz i h h')
  obtain ⟨F, hFX, hF⟩ := exists_stalk_totalLeftPullback_of_flat _ S φ q G 0 hLE hflat
  obtain ⟨e₁⟩ := hFX (-1)
  obtain ⟨e₀⟩ := hFX 0
  obtain ⟨g₁⟩ := stalk_modulePullback_free_of_etaleModuleHasRank S φ q _ r₁ h₁
  obtain ⟨g₀⟩ := stalk_modulePullback_free_of_etaleModuleHasRank S φ q _ r₀ h₀
  refine ⟨F, ⟨e₁ ≪≫ g₁⟩, ⟨e₀ ≪≫ g₀⟩, fun i h h' => ?_, hF⟩
  obtain ⟨e⟩ := hFX i
  have hAdd : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor) S φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  exact ((Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor) S φ ⋙
    Stacks.sheafModuleFiberOfCommRing q S).map_isZero (hz i h h')).of_iso e

end HodgeAtoms.Stack
