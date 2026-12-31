module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_algebraic
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowdown_hodge_pullback
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowdown_cycle_pushforward
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowdown_blowup_birational
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowdown_push_pull
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.BlowUp.Defs
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
public import Hironaka.AnalyticSpace.KSpace
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.GCDMonoid.PUnit
import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Galois.Basic
import Mathlib.CategoryTheory.Galois.FullSubcategory
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Nat.Upto
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Separation.CompletelyRegular
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import Oka.Topology.Sheaves.Cohomology.Basic
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.AlgebraicGeometry.Curves.Family
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- If `W` is the blowup of the smooth projective complex fourfold `V` along a smooth irreducible
proper closed subscheme and `W` is again a smooth projective fourfold, algebraicity of rational
degree-four Hodge classes descends from `W` to `V`. -/
@[blueprint "fourfold_hodge_algebraic_blowdown"]
theorem fourfoldHodgeAlgebraic_blowdown
    (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
    [IsLocallyNoetherian V.left] [IsProjective V.hom]
    [LocallyOfFiniteType V.hom]
    [Smooth V.hom] [SmoothOfRelativeDimension 4 V.hom]
    [T2Space (ComplexPoint V)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint V), ParacompactSpace U]
    (W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral W.left]
    [IsLocallyNoetherian W.left] [IsProjective W.hom]
    [LocallyOfFiniteType W.hom]
    [Smooth W.hom] [SmoothOfRelativeDimension 4 W.hom]
    [T2Space (ComplexPoint W)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint W), ParacompactSpace U]
    (C : V.left.IdealSheafData) (b : W.left ⟶ V.left)
    (hC : C.support ≠ ⊤) (hCsmooth : Smooth (C.subschemeι ≫ V.hom))
    (hCirr : IrreducibleSpace C.subscheme)
    (hb : b ≫ V.hom = W.hom) (e : W.left ≅ C.blowUp) (he : e.hom ≫ C.blowUpπ = b)
    (hW : FourfoldHodgeAlgebraic W) : FourfoldHodgeAlgebraic V := by
  classical
  letI : V.left.Over (Spec (CommRingCat.of ℂ)) := ⟨V.hom⟩
  letI : LocallyOfFiniteType (V.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType V.hom)
  letI : W.left.Over (Spec (CommRingCat.of ℂ)) := ⟨W.hom⟩
  letI : LocallyOfFiniteType (W.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType W.hom)
  let bOver : W ⟶ V := Over.homMk b hb
  have hProper : IsProper b := by
    have hBlow : IsProper C.blowUpπ :=
      AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isProper_π C
    haveI : IsProper C.blowUpπ := hBlow
    haveI : IsProper e.hom := inferInstance
    have hComp : IsProper (e.hom ≫ C.blowUpπ) := inferInstance
    rwa [he] at hComp
  have hBirational : Scheme.BirationalOver b (𝟙 V.left) :=
    blowdown_blowup_birational V.left W.left C b hC e he
  haveI : IsProper bOver.left := hProper
  have hPullback := blowdown_hodge_pullback V W bOver
  obtain ⟨hNatural, hHodge⟩ := hPullback
  unfold FourfoldHodgeAlgebraic at hW ⊢
  dsimp only at hW ⊢
  intro x hx
  obtain ⟨a, haHodge, hax⟩ := Submodule.mem_map.mp hx
  have hb := hHodge a haHodge
  let eW := (rationalCohomologyLinearEquivSingularCohomology W 4).trans
    (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
      ((Classical.choose (betti_hc_cochain_comparison ℚ)) (TopCat.of (ComplexPoint W)))).toLinearEquiv.symm)
  have hmem := Submodule.mem_map_of_mem (f := eW.toLinearMap) hb
  have hrangeW := hW hmem
  obtain ⟨γ, hγ⟩ := LinearMap.mem_range.mp hrangeW
  have hNat := hNatural a
  have hγEq := hγ.trans hNat
  rw [hax] at hγEq
  have hk : 2 ≤ 4 := by decide
  have h2γ := blowdown_cycle_pushforward W V bOver hk γ
  have h4x := blowdown_push_pull W V bOver hBirational hk x
  refine LinearMap.mem_range.mpr
    ⟨TensorProduct.map LinearMap.id (HodgeAtoms.Chow.ChowGroup.map ℂ bOver.left).toIntLinearMap γ, ?_⟩
  rw [hγEq] at h2γ
  exact h2γ.trans h4x

end HodgeAtoms
