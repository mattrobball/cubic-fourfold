module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.def.ordinary_fundamental_class_of_smooth_dm_stack_in_rational_chow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.virtual_class_eq_behrend_fantechi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_smooth_ordinary
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.DFinsupp.Encodable
public import Mathlib.Data.DFinsupp.FiniteInfinite
public import Mathlib.Data.DFinsupp.Interval
public import Mathlib.Data.DFinsupp.Multiset
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Int.Range
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- On a smooth expected-dimensional open substack of the stable-map stack, the open
restriction of the virtual fundamental class is the ordinary fundamental class. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class"]
theorem smoothVirtualClass
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StackOver (Spec (CommRingCat.of ℂ)))
    (j : StackOver.Hom U (stableMapDMRealization Y n β))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hU : IsSeparatedDMFiniteType U)
    (openImmersion : representableOpenImmersion (stableMapDMRealization Y n β).X.toSchPseudofunctor
      U.X.toSchPseudofunctor j.left)
    (flat : IsFlatMorphismDMStacks j.left)
    (pure : IsPureRelativeDimensionDMStacks j.left 0)
    (smoothU : SmoothAlgebraicStackOfDimension U
      ((d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β + (n : ℤ) - 3)) :
    let D : ℤ := (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β + (n : ℤ) - 3
    rationalChowReindex (X := U.X) (Int.add_zero D)
        (rationalChowFlatPullback hU hM j flat 0 pure D (virtualFundamentalClass Y n β D)) =
      ordinaryFundamentalClass U D hU.1 hU.2.1 hU.2.2 smoothU := by
  obtain ⟨B, b, hB, p, r₁, r₀, E, witness, hDegree, hEq⟩ :=
    virtualClass_eq_behrendFantechi Y d n β
  obtain ⟨pU, EU, witnessU, hPull⟩ :=
    behrendFantechi_openRestrictionDatum hM hB p r₁ r₀ E witness j hU openImmersion flat pure
  have smoothU' : SmoothAlgebraicStackOfDimension U (b + (r₀ : ℤ) - r₁) := hDegree ▸ smoothU
  have hOrd := behrendFantechi_smoothOrdinary hU hB pU r₁ r₀ EU witnessU smoothU'
  have key : ∃ s : SmoothAlgebraicStackOfDimension U (b + (r₀ : ℤ) - r₁),
      rationalChowReindex (X := U.X) (Int.add_zero (b + (r₀ : ℤ) - r₁))
          (rationalChowFlatPullback hU hM j flat 0 pure (b + (r₀ : ℤ) - r₁)
            (virtualFundamentalClass Y n β (b + (r₀ : ℤ) - r₁))) =
        ordinaryFundamentalClass U (b + (r₀ : ℤ) - r₁) hU.1 hU.2.1 hU.2.2 s :=
    ⟨smoothU', by
      rw [hEq]
      rw [hPull]
      exact hOrd⟩
  obtain ⟨s, hks⟩ := hDegree.symm ▸ key
  intro D
  exact hks

end HodgeAtoms.Stack
