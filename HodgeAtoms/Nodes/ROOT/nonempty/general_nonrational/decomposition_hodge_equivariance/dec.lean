module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import Hironaka.Scheme.Smooth.BlowUpSmooth
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.Geometry.Hodge.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Int.Range
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.GradedAlgebra.FiniteType
public import TauCeti.Topology.Algebra.ConstMulAction

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open TauCeti TauCeti.Hodge HodgeAtoms.TwistInvariance
open scoped BigOperators DirectSum TensorProduct

namespace HodgeAtoms

section

variable {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [SmoothOfRelativeDimension n fX] [IsProjective fX]
    (I : X.IdealSheafData) [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)

/-- The `l`-th exceptional component of the blowup decomposition map in total degree `deg`
(`2l + 2 ≤ deg`): for the blowup `X̃ = Bl_Z X` with exceptional divisor `j : D → X̃`,
projection `π : D → Z` and `p = c₁(O_D(1)) = -j^*[D]`, the `ℚ`-linear map
`H^{deg-2l-2}(Z;ℚ) → H^deg(X̃;ℚ)`, `β ↦ j_*(p^l ∪ π^*β)`. The Gysin map `j_*` uses the
fundamental classes of `D(ℂ)` and `X̃(ℂ)` normalized by their holomorphic charts (the class is
unique, `analytic_manifold_orientation_fundamental_class`). -/
def blowupDecompositionExceptional (l deg : ℕ) (hdeg : 2 * l + 2 ≤ deg) :
    Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) (deg - 2 * l - 2) →ₗ[ℚ]
      Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))) deg :=
  let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
  let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
  let YD : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
  let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
  let jOver : YD ⟶ YB :=
    Over.homMk I.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
  let πOver : YD ⟶ YZ := masterExceptionalProj YX I
  let TZ := TopCat.of (ComplexPoint YZ)
  let TD := TopCat.of (ComplexPoint YD)
  let jTop : TD ⟶ TopCat.of (ComplexPoint YB) := TopCat.ofHom (Point.continuousMap jOver)
  let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
  let hCart : I.exceptionalDivisor.IsEffectiveCartier :=
    blowupExceptionalDivisor_isEffectiveCartier I
  let O1 := cartierDivisorRestrictedBundle I.exceptionalDivisor hCart
  letI : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
  letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  letI : IsProjective YX.hom := by
    dsimp [YX]
    infer_instance
  letI : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
  letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  letI : IsProjective YD.hom :=
    closedSubscheme_isProjective ℂ YB.hom I.exceptionalDivisor.subschemeι
  letI : T2Space (ComplexPoint YD) := IsProjective.complexPoint_t2Space
  letI : CompactSpace (ComplexPoint YD) := IsProjective.complexPoint_compactSpace
  letI : T2Space (ComplexPoint YB) := IsProjective.complexPoint_t2Space
  letI : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace
  letI : SecondCountableTopology (ComplexPoint YD) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (n - 1) → ℂ) (ComplexPoint YD)
  letI : SecondCountableTopology (ComplexPoint YB) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ) (ComplexPoint YB)
  let nD : ℕ := 2 * (n - 1)
  let nB : ℕ := 2 * n
  let orientationD := complexChartTauOrientation (n - 1) (ComplexPoint YD)
  let orientationB := complexChartTauOrientation n (ComplexPoint YB)
  letI : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := orientationD.choose
  letI : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB) := orientationB.choose
  let oD := orientationD.choose_spec.choose
  let oB := orientationB.choose_spec.choose
  let compD : ∀ j : ℕ,
      TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j ≃ₗ[ℚ]
        Cohomology ℚ TD j :=
    fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TD))).toLinearEquiv
  let p : Cohomology ℚ TD 2 :=
    (integralToRationalCohomology TD 2) (algebraicLineBundleFirstChernClass YD (n - 1) O1)
  let pPow : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * l) :=
    (singularCohomologyCupPower TD (K := ℚ) ((compD 2).symm p)).1 l
  let d := deg - 2 * l - 2
  -- `β ↦ p^l ∪ π^*β ∈ H^{2l+d}(D;ℚ)`
  let cupP : Cohomology ℚ TZ d →ₗ[ℚ] Cohomology ℚ TD (2 * l + d) :=
    (compD (2 * l + d)).toLinearMap ∘ₗ
      (TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom (2 * l) d (2 * l + d) rfl
        pPow) ∘ₗ (compD d).symm.toLinearMap ∘ₗ cohomologyMap ℚ d πTop
  have hin : 2 * l + d = ((deg - 2 : ℕ) : ℤ).toNat := by dsimp [d]; omega
  have hm : (0 : ℤ) ≤ ((deg - 2 : ℕ) : ℤ) := by omega
  have ht : (0 : ℤ) ≤ ((deg - 2 : ℕ) : ℤ) - ((nD : ℤ) - (nB : ℤ)) := by dsimp [nD, nB]; omega
  have hout : (((deg - 2 : ℕ) : ℤ) - ((nD : ℤ) - (nB : ℤ))).toNat = deg := by
    dsimp [nD, nB]; omega
  let castIn := (eqToIso (congrArg (Cohomology ℚ TD) hin)).toLinearEquiv
  let gysin := complexOrientedGysinPushforward ℚ nD nB (ComplexPoint YD) (ComplexPoint YB)
    oD oB jTop ((deg - 2 : ℕ) : ℤ)
  (eqToIso (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint YB))) hout)).toLinearEquiv.toLinearMap
    ∘ₗ (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left ht)).hom ∘ₗ gysin ∘ₗ
    (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm).symm).hom ∘ₗ castIn.toLinearMap ∘ₗ cupP

/-- Iritani's map `dec` (arXiv:2604.10028v2, Remark 9, equation (dec); Voisin I, Theorem 7.31):
for the blowup `φ : X̃ = Bl_Z X → X` of a smooth center `Z` of codimension `r`, with
exceptional divisor `j : D → X̃`, projection `π : D → Z` and `p = c₁(O_D(1))`,
`dec : H^*(X;ℚ) ⊕ ⨁_{l=0}^{r-2} H^*(Z;ℚ) → H^*(X̃;ℚ)`,
`dec(α, β_0, …, β_{r-2}) = φ^*α + ∑_l j_*(p^l ∪ π^*β_l)`, on total rational singular cohomology
of the complex points; a class of degree `d` in the `l`-th copy of `H^*(Z)` goes to degree
`d + 2l + 2` (the Tate twist `(-l-1)`). -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec"]
def blowupDecompositionMap :
    ((⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk fX))) k : Type)) ×
      (Fin (r - 1) →
        ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))) k :
          Type))) →ₗ[ℚ]
      ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))) k : Type) :=
  let TZ := TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))
  let TB := TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))
  let φOver : Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX := Over.homMk I.blowUpπ rfl
  let φTop : TB ⟶ TopCat.of (ComplexPoint (Over.mk fX)) :=
    TopCat.ofHom (Point.continuousMap φOver)
  let lofB (k : ℕ) := DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TB i : Type)) k
  let base := DirectSum.toModule ℚ ℕ _ (fun k => lofB k ∘ₗ cohomologyMap ℚ k φTop)
  let exc (l : Fin (r - 1)) := DirectSum.toModule ℚ ℕ _ (fun d =>
    have h : d = d + 2 * l.val + 2 - 2 * l.val - 2 := by omega
    lofB (d + 2 * l.val + 2) ∘ₗ
      blowupDecompositionExceptional fX n r I hr hrn l.val (d + 2 * l.val + 2) (by omega) ∘ₗ
      (eqToIso (congrArg (Cohomology ℚ TZ) h)).toLinearEquiv.toLinearMap)
  base ∘ₗ LinearMap.fst ℚ _ _ +
    ∑ l : Fin (r - 1), exc l ∘ₗ LinearMap.proj l ∘ₗ LinearMap.snd ℚ _ _

end

end HodgeAtoms
