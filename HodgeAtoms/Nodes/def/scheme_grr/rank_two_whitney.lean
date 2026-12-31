module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.TotalChernClass
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.ComplexPowerSum
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.TotalChernClass
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.ChernRootJets

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- For an extension of one line bundle by another, the first Chern class of the
middle term is the sum of the two first Chern classes and the second Chern class
is their product. -/
theorem totalChernClassOfModule_extension_components (S : ShortComplex X.Modules)
    (hS : S.ShortExact)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₁]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₂]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₃]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₁ 1]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₃ 1] :
    TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₂) =
        TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₁) +
          TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₃) ∧
      TotalChowClass.homComponent 2 (totalChernClassOfModule C sX S.X₂) =
        TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₁) *
          TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₃) := by
  have h0 : ∀ (L : X.Modules)
      [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L]
      [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1],
      TotalChowClass.homComponent 0 (totalChernClassOfModule C sX L) = 1 := by
    intro L _ _
    rw [totalChernClassOfModule_eq_totalChern C sX L 1]
    exact TotalChowClass.homComponent_zero_totalChern C sX L 1
  have h2 : ∀ (L : X.Modules)
      [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L]
      [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1],
      TotalChowClass.homComponent 2 (totalChernClassOfModule C sX L) = 0 := by
    intro L _ _
    refine TotalChowClass.ext fun p => ?_
    rw [TotalChowClass.homComponent_apply]
    split_ifs with hp
    · subst hp
      rw [totalChernClassOfModule_eq_totalChern C sX L 1]
      exact totalChern_apply_of_lt C sX L 1 (by norm_num)
    · rfl
  have hW := totalChernClassOfModule_eq_mul_of_shortExact C sX S hS
  have hj := TotalChowClass.homComponent_mul_jets (h0 S.X₁) (h0 S.X₃)
  rw [← hW, h2 S.X₁, h2 S.X₃] at hj
  exact ⟨hj.2.1, by simpa using hj.2.2⟩

end HodgeAtoms.SchemeGRR
