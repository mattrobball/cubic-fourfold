module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_etaleModuleHasRank_empty

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On a stack with no geometric point, a relative perfect obstruction theory has every
pair of resolution ranks. -/
theorem RelativePerfectObstructionTheory.hasRanks_of_not_nonempty_geometricPoint
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsAlgebraicStack Y}
    (E : RelativePerfectObstructionTheory f hX hY)
    (hNo : ¬ Nonempty (GeometricPoint X)) (r₁ r₀ : ℕ) : E.HasRanks r₁ r₀ := by
  exact ⟨pot_etaleModuleHasRank_of_not_nonempty_geometricPoint hNo
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj
        (E.resolution.X (-1))) r₁,
    pot_etaleModuleHasRank_of_not_nonempty_geometricPoint hNo
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj
        (E.resolution.X 0)) r₀⟩

/-- On a stack with no geometric point, for every integer `d` there is a pair of resolution
ranks of a relative perfect obstruction theory whose difference is `d`. -/
theorem exists_hasRanks_difference_of_not_nonempty_geometricPoint
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsAlgebraicStack Y}
    (E : RelativePerfectObstructionTheory f hX hY)
    (hNo : ¬ Nonempty (GeometricPoint X)) (d : ℤ) :
    ∃ r₁ r₀ : ℕ, E.HasRanks r₁ r₀ ∧ (r₀ : ℤ) - (r₁ : ℤ) = d := by
  by_cases hd : 0 ≤ d
  · refine ⟨0, d.toNat, E.hasRanks_of_not_nonempty_geometricPoint hNo 0 d.toNat, ?_⟩
    simp [Int.toNat_of_nonneg hd]
  · have hneg : 0 ≤ -d := by omega
    refine ⟨Int.toNat (-d), 0, E.hasRanks_of_not_nonempty_geometricPoint hNo _ 0, ?_⟩
    rw [Int.toNat_of_nonneg hneg]
    omega

end HodgeAtoms.Stack
