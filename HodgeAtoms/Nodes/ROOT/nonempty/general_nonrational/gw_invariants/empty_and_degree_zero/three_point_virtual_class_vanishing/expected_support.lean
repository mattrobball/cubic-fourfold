module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support.square_extra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.api
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.CategoryTheory.Abelian.Preradical.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Galois.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.DFinsupp.FiniteInfinite
public import Mathlib.Data.DFinsupp.Multiset
import Mathlib.Data.Nat.Upto
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Order.Sigma
import Mathlib.SetTheory.Cardinal.Free

@[expose] public noncomputable section

set_option cleanup.letToHave false

open AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

/-- The virtual class is supported in its expected Chow degree. -/
@[blueprint "degree_zero_three_point_class_vanishing.expected_support"]
theorem virtualFundamentalClass_expectedSupport (Y : SmoothProjectiveComplexVariety)
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    let d := hd.choose
    letI : SmoothOfRelativeDimension d Y.structureMap := hd.choose_spec
    ∀ k : ℤ, k ≠ (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β + (n : ℤ) - 3 →
      virtualFundamentalClass Y n β k = 0 := by
  intro hd d
  let : SmoothOfRelativeDimension d Y.structureMap := hd.choose_spec
  have hspec : StableMapVirtualClassWithDegree.{0, 0} Y d n β (virtualFundamentalClass Y n β) :=
    (expectedDimensionAndChowDegree.{0, 0} Y d n β).choose_spec
  rw [StableMapVirtualClassWithDegree_eq] at hspec
  delta IsVirtualFundamentalClass at hspec
  refine stableMapUniversalSquareWith_extra_elim _ hspec fun {_ _} _ _ hData => ?_
  dsimp only at hData
  delta IsVirtualFundamentalClassOnSlice at hData
  rcases hData with
    ⟨hM, hSep, hFT, hU, hB, hC, h, b, F, eF, hp, hρ, tr, system, hc, hBdim, pOver, hpOver,
      _, _, _, _, _, hObs⟩
  rcases hObs.2.2.2 with ⟨a, a', aS, hbc, hproj, hExtra⟩
  rcases hExtra.2 with ⟨ι, hFin, partition, hPiece, hProper, hProperties⟩
  intro k hk
  exact hProperties.2.2.1 k (by rw [← add_sub_assoc]; exact hk)

end HodgeAtoms
