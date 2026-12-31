module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_nonempty
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Sigma.Interval
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UniformSpace.Closeds
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses degreeOnNumericalQuotient)

theorem bundleRank_def (F : SmoothProjectiveComplexVariety) (E : FiniteLocallyFreeSheaf F.scheme) :
    bundleRank F E = (exists_isConstantRank F E).choose := by
  rfl

theorem bundleFirstChernDegree_apply (F : SmoothProjectiveComplexVariety)
    (E : FiniteLocallyFreeSheaf F.scheme) (d : effectiveNumericalCurveClasses F.over.hom) :
    bundleFirstChernDegree F E d =
      degreeOnNumericalQuotient F.over.hom (FiniteLocallyFreeSheaf.det E) d.1 := by
  rfl

theorem equivariantEulerFactor_def (α : ℤ) (k : ℤ) :
    equivariantEulerFactor α k = LaurentPolynomial.C ((α : ℂ) ^ k) * LaurentPolynomial.T k := by
  rfl

theorem polyInvLambdaToLaurent_def :
    polyInvLambdaToLaurent = Polynomial.aeval (LaurentPolynomial.T (-1)) := by
  rfl

theorem invTwistCohomologyClass_def (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) :
    invTwistCohomologyClass F hW V =
      ∑ j ∈ Finset.range (TopologicalSpace.dim F.over.left + 1),
        LaurentPolynomial.T (-(j : ℤ)) ⊗ₜ[ℂ] (twistCohomologyClass F hW V (-1)).coeff j := by
  rfl

theorem equivariantEulerClass_def (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) :
    equivariantEulerClass F hW V =
      (∏ α : W, equivariantEulerFactor α (bundleRank F (V α) : ℤ)) •
        invTwistCohomologyClass F hW V := by
  rfl

theorem stableMapIndexVirtualRank_def (F : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (E : FiniteLocallyFreeSheaf F.scheme) :
    stableMapIndexVirtualRank F m β E =
      let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
      letI : SmoothOfRelativeDimension hd.choose F.over.hom := hd.choose_spec
      letI : SecondCountableTopology (ComplexPoint F.over) :=
        @ComplexPoint.secondCountableTopology F.over _ _
          (SmoothOfRelativeDimension.smooth hd.choose F.over.hom)
      let r := (exists_isConstantRank F E).choose
      let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
        ⟨E, (exists_isConstantRank F E).choose_spec⟩
      (r : ℤ) + (((TopCat.of (ComplexPoint F.over)).singularKronecker ℤ 2
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint F.over)) 2).hom
          (algebraicVectorBundleFirstChernClass F.over hd.choose r V'))).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison
          (TopCat.of (ComplexPoint F.over)) 2 β)) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At every geometric point of `M_{0,m}(F, β)`, the alternating fiber ranks of any two-term
resolution of the index `Rπ_* f^* E` equal the virtual rank `rank(E) + c₁(E) · β`. -/
theorem stableMapIndexVirtualRank_eq_fiberRank (F : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (E : FiniteLocallyFreeSheaf F.scheme)
    (U : Stack.StableMapUniversalCurve F m β)
    (hM : IsDeligneMumford (Stack.stableMapDMRealization F m β).X)
    (R : Stack.StableMapIndexResolution U hM
      ((Stack.normalChartEtaleModule F.scheme).obj E.obj))
    (x : (Stack.stableMapDMRealization F m β).X.toSchPseudofunctor.CoGrothendieck)
    (t : x.base) :
    ((R.EA.pullback x).rank t : ℤ) - (R.EB.pullback x).rank t =
      stableMapIndexVirtualRank F m β E := by
  have hne : Nonempty (Stack.StackPoints (Stack.stableMapDMRealization F m β).X) :=
    ⟨Stack.StackPoints.ofObj x.fiber t⟩
  have hrank := Stack.universalCurvePushforwardRank_holds F m β hne U
  have h := hrank (bundleRank F E) ⟨E, by
    rw [bundleRank_def]; exact (exists_isConstantRank F E).choose_spec⟩
  rw [R.rank_A x t, R.rank_B x t]
  exact h R

theorem eulerTwistedCorrelatorFixedClass_def (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (a : Fin m → CohomologyRing F) (k : Fin m → ℕ) :
    eulerTwistedCorrelatorFixedClass F hW V m β a k =
      (∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F m β (V α)))) *
        polyInvLambdaToLaurent ((qrrTwistedCorrelator F W hW V m k).1 β a) := by
  rfl

theorem eulerNormalizationTwistedCorrelator_def (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (m : ℕ)
    (d : effectiveNumericalCurveClasses F.over.hom)
    (a : Fin m → CohomologyRing F) (k : Fin m → ℕ) :
    eulerNormalizationTwistedCorrelator F hW V m d a k =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        eulerTwistedCorrelatorFixedClass F hW V m β a k := by
  rfl

theorem eulerNormalizationWeight_apply (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (d : Multiplicative (effectiveNumericalCurveClasses F.over.hom)) :
    eulerNormalizationWeight F hW V d =
      ∏ α : W, equivariantEulerFactor α (-(bundleFirstChernDegree F (V α) d.toAdd)) := by
  rfl

theorem eulerJTerm_def {Γ Γ' J : Type} [AddCommMonoid Γ] [AddCommMonoid Γ'] [LinearOrder J]
    (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (emb : Γ →+ Γ')
    {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (novikovWeight : Γ → LaurentPolynomial ℂ) (n : ℕ)
    (t : EulerLoopStage ω' degx pos H n)
    (a : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) :
    eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n t a =
      let m := a.1
      let d := a.2.1
      let k := a.2.2.1
      let i := a.2.2.2.1
      let k₀ := a.2.2.2.2
      let g : EulerStage ω' degx pos n :=
        (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
          (Ideal.Quotient.mk (novikovFiltration ω' degx pos n) (eulerPolyMonomial Γ' degx 0 (emb d)) *
            laurentToEulerStage ω' degx pos n (novikovWeight d))) *
          eulerStageCorrelator ω' degx pos degΓ' corr φ deg n d
            (Fin.snoc (α := fun _ => EulerStage ω' degx pos n ⊗[ℂ] H)
              (fun j => eulerLoopCoeff ω' degx pos H n (k j : ℤ) t) (1 ⊗ₜ[ℂ] φ i))
            (Fin.snoc (α := fun _ => ℕ) k k₀)
      insertLaurentClass ω' degx pos n k₀ (eulerStageTwist ω' degx pos degΓ' (deg i : ℤ) n g)
        (dualClass i) := by
  rfl

theorem eulerJStage_def {Γ Γ' J : Type} [AddCommMonoid Γ] [AddCommMonoid Γ'] [LinearOrder J]
    (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (emb : Γ →+ Γ')
    {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (novikovWeight : Γ → LaurentPolynomial ℂ) (n : ℕ)
    (t : EulerLoopStage ω' degx pos H n) :
    eulerJStage degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n t =
      (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω' degx pos n)) ⊗ₜ[ℂ] (1 : H) + t +
        ∑ᶠ a ∈ JIndex Γ I,
          eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n t a := by
  rfl

/-- If the `eulerJTerm` family has infinite support on `JIndex Γ I`, the finsum placeholder
`eulerJStage` collapses to `z ⊗ 1 + t`: the finsum is `0` by the Mathlib convention. -/
theorem eulerJStage_eq_z_add_t_of_infinite_support {Γ Γ' J : Type} [AddCommMonoid Γ]
    [AddCommMonoid Γ'] [LinearOrder J]
    (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (emb : Γ →+ Γ')
    {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (novikovWeight : Γ → LaurentPolynomial ℂ) (n : ℕ)
    (t : EulerLoopStage ω' degx pos H n)
    (h : (JIndex Γ I ∩ Function.support
      (fun a => eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n t a)).Infinite) :
    eulerJStage degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n t =
      (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω' degx pos n)) ⊗ₜ[ℂ] (1 : H) + t := by
  rw [eulerJStage_def, finsum_mem_eq_zero_of_infinite h, add_zero]

/-- If the `eulerJTerm` family has finite support on `JIndex Γ I`, the finsum placeholder
`eulerJStage` is the finite sum of all its nonzero terms. -/
theorem eulerJStage_eq_of_finite_support {Γ Γ' J : Type} [AddCommMonoid Γ]
    [AddCommMonoid Γ'] [LinearOrder J]
    (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (emb : Γ →+ Γ')
    {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (novikovWeight : Γ → LaurentPolynomial ℂ) (n : ℕ)
    (t : EulerLoopStage ω' degx pos H n)
    (hS : (JIndex Γ I ∩ Function.support
      (fun a => eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n t a)).Finite) :
    eulerJStage degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n t =
      (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω' degx pos n)) ⊗ₜ[ℂ] (1 : H) + t +
        ∑ a ∈ hS.toFinset,
          eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n t a := by
  rw [eulerJStage_def, finsum_mem_eq_sum _ hS]

end HodgeAtoms.QRR
