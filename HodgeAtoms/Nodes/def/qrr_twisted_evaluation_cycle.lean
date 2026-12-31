module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.Range
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Algebra.Module.ModuleTopology

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- The twisted evaluation cycle
`P^{b,j}_{F,V,n,β} = ev_*(c_j(Rπ_* f^* V) ∩ (ψ_1^{b_1} ∩ ⋯ ∩ ψ_n^{b_n} ∩ [M]^vir))` in
`CH_{D - |b| - j}(F^n)_ℚ`, for the vector bundle `V = ⨁_α V_α` on `F` graded by the finite set `W`
of nonzero integers, and `M = M_{0,n}(F, β)` of virtual dimension `D`. -/
@[blueprint "def.qrr_twisted_evaluation_cycle"]
def qrrTwistedEvaluationCycle
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (j : ℕ) :
    let D : ℤ := gwVirtualDimension F n β
    letI : IsLocallyNoetherian (schemePower F.over n).left :=
      (schemePower_projective_integral F n).2.1
    TensorProduct ℤ ℚ
      (Chow.ChowGroup (schemePower F.over n).left (D - ∑ i, (b i : ℤ) - (j : ℤ))) := by
  let D : ℤ := gwVirtualDimension F n β
  let M := stableMapDMRealization F n β
  let Fn := schemePower F.over n
  have hFnProps := schemePower_projective_integral F n
  letI : IsLocallyNoetherian Fn.left := hFnProps.2.1
  letI : IsSeparated Fn.hom := hFnProps.2.2.2.2.1
  letI : LocallyOfFiniteType Fn.hom := hFnProps.2.2.2.1
  letI : QuasiCompact Fn.hom := hFnProps.2.2.2.2.2
  letI : Fn.left.Over (Spec (.of ℂ)) := ⟨Fn.hom⟩
  letI : LocallyOfFiniteType (Fn.left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  let FnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Fn.left, schemeStackMap Fn.hom⟩
  have hM := stableMapDMRealization_dm F n β
  have hMprop := (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2
  have hFn : IsDeligneMumford FnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack FnStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack FnStack := schemeStackOver_dm_ft Fn
  let ev : StackOver.Hom M FnStack := evaluationProductMorphism F n β
  have hEvProper : IsProperMorphismDMStacks hM hFn ev :=
    properDMStack_hom_isProper hM hFn hMprop ev
  -- `ψ_1^{b_1} ∩ ⋯ ∩ ψ_n^{b_n} ∩ [M]^vir`, of degree `D - |b|`.
  let descendant : rationalChowGroup M.X (D - ∑ i, (b i : ℤ)) :=
    DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) (D - ∑ i, (b i : ℤ))
      (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M.X d) D (virtualFundamentalClass F n β D)))
  let degree : ℤ := D - ∑ i, (b i : ℤ) - (j : ℤ)
  let pushed := chowProperPushforward ℂ degree hM hFn ev hEvProper
    (qrrTwistingOperation n β W hW V j (D - ∑ i, (b i : ℤ)) descendant)
  exact LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Fn.left degree).toIntLinearMap pushed

end HodgeAtoms
