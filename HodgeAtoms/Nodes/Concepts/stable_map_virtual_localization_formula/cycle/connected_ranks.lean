module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank

/-!
# Constant ranks on a connected stack

A finite locally free module on a connected Deligne–Mumford stack has constant rank. So the two
bundles of a two-term obstruction theory on such a stack have constant ranks.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- A finite locally free module on a connected Deligne–Mumford stack has constant rank. -/
theorem exists_etaleModuleHasRank_of_connected {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    [ConnectedSpace (StackPoints Y)] (M : DifferentialStackModules Y)
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) M) :
    ∃ ρ, EtaleModuleHasRank ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison Y).inv).obj M) ρ := by
  obtain ⟨E, ρ, hE, ⟨e⟩⟩ := exists_stackFiniteLocallyFreeModule_etaleIso_and_rank hY M hM
  exact ⟨ρ, etaleModuleHasRank_of_iso
    ((sheafRestrictEquiv (structureSheafComparison Y)).unitIso.app (stackFiniteLocallyFree_toEtale E) ≪≫
      (SheafOfModules.restrictScalars (structureSheafComparison Y).inv).mapIso e)
    (stackFiniteLocallyFree_toEtale_hasRank hY E ρ hE)⟩

/-- On a connected stack, the obstruction theory of a two-term presentation has constant ranks. -/
theorem exists_hasRanks_of_connected {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) [ConnectedSpace (StackPoints X)]
    (A : RelativeDmCotangentPresentation f)
    {E : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))}
    (P : GlobalTwoTermPresentation X hX E) (φ : E ⟶ A.cotangentObject hX hB)
    (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ))
    (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ)) :
    ∃ r₁ r₀ : ℕ, (relativeObstructionTheoryOfTwoTermMorphism hX hB A P φ).HasRanks r₁ r₀ := by
  let T := relativeObstructionTheoryOfTwoTermMorphism hX hB A P φ
  obtain ⟨r₁, h₁⟩ := exists_etaleModuleHasRank_of_connected hX (T.resolution.X (-1))
    T.finiteLocallyFreeMinusOne
  obtain ⟨r₀, h₀⟩ := exists_etaleModuleHasRank_of_connected hX (T.resolution.X 0)
    T.finiteLocallyFreeZero
  exact ⟨r₁, r₀, h₁, h₀⟩

end HodgeAtoms.Stack
