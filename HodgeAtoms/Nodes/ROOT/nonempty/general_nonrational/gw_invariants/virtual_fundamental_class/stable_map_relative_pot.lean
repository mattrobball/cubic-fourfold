module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.stable_map_universal_square_mono_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.prestable_curve_stack_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component_public.homologicalDegreeComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Category.Ring.FilteredColimitsLocal
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.Cat.Terminal
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Internal.Limits
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Sigma.Interval
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.ModelTheory.Bundled
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.StarOrdered
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UniformSpace.Closeds
public import Std.Sat.CNF.Basic

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry

open CategoryTheory Opposite in
/-- The stack of `n`-marked genus-zero prestable curves over `Spec ℂ` is a smooth algebraic stack of
dimension `n - 3`. -/
private theorem prestableCurveStack_smoothOfDimension_complex (n : ℕ)
    (hBG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ, IsGroupoid ((prestableCurveStack n (Spec (.of ℂ))).obj ⟨T⟩))
    (hBS : (prestableCurveStack n (Spec (.of ℂ))).IsStack (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (hB : IsAlgebraicStack (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X) :
    SmoothAlgebraicStackOfDimension
      (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS) ((n : ℤ) - 3) := by
  exact ⟨hB, prestableCurveStack_smooth n _ _,
    fun x => prestableCurveStack_relativeDimension n ℂ _ _ x⟩

/-- On the universal stable-map comparison square `p : M → B_n` over `Spec ℂ` with `B_n` smooth
of pure dimension `n - 3`, the canonical obstruction complex `E = Rπ_*(F^* Ω_Y ⊗ ω_π[1])` and
morphism `φ : E → L_{M/B_n}` are realized by a globally presented
`RelativePerfectObstructionTheory`. -/
@[blueprint "stable_map_relative_pot"]
theorem stableMapRelativePOT
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    stableMapUniversalSquareWith Y n β (some (fun {B C} p q =>
      letI := degreeStableMapProperty_isClosed Y n β
      let component := HilbertGraph.homologicalDegreeComponent.{0} Y n β
      let moduli : StackOver (Spec (CommRingCat.of ℂ)) :=
        StackOver.ofSlice (degreeStableMapProperty Y n β).fullsubcategory
          component.choose component.choose_spec.choose
      let p' : StackInGroupoids.Hom moduli.X B := p
      let U := twoFibreProductStack p' q
      let π : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst p' q
      let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p' q
      Nonempty (StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) moduli p' q π ρ
        (twoFibreProductComm p' q)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)))) := by
  set_option backward.isDefEq.respectTransparency false in
  refine stableMapUniversalSquareWith_mono_slice Y n β ?_ (stableMapPerfectObstructionTheory Y n β)
  intro hBG hBS hCG hCS p q hp hq hP
  refine hP.elim fun hM h₁ => h₁.elim fun hU h₂ => h₂.elim fun hB h₃ => h₃.elim fun hC h₄ =>
    h₄.elim fun h h₅ => h₅.elim fun b h₆ => h₆.elim fun F h₇ => h₇.elim fun eF h₈ =>
    h₈.elim fun hdiag h₉ => h₉.elim fun hρ h₁₀ => h₁₀.elim fun tr h₁₁ =>
    h₁₁.elim fun system h₁₂ => h₁₂.elim fun hc hx => ?_
  have hh : (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).toBase
      = h := (IsUniversalStableMapTargetAbsoluteLift.eq_sliceToBase Y n β p q h F hx.1).elim fun _ e => e.symm
  exact nonempty_stableMapRelativePOTData_on_square Y n β (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).toBase _
    (prestableCurveStack_smoothOfDimension_complex n hBG hBS hB) p q hp hM hU hB hC h (hq.trans hh) b F eF hdiag hρ tr system hc
    hx.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2

end HodgeAtoms.Stack
