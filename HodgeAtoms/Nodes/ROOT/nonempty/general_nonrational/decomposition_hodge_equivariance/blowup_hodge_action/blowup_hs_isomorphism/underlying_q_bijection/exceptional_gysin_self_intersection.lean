module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Hironaka.Scheme.Smooth.BlowUpSmooth
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import Mathlib.Algebra.GroupWithZero.Action.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_self_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cup_power_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.Category.ModuleCat.Algebra

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Self-intersection formula for the exceptional divisor of a smooth blow-up.

For every smooth connected projective complex variety `X` of complex dimension `n` and every
smooth connected closed subvariety `ι : Z → X` of complex codimension `r ≥ 2`, let
`φ : X̃ = Bl_Z X → X` be the blow-up along `Z`, `D` its exceptional divisor (isomorphic over `Z`
to `P(N_{Z/X})`), `j : D → X̃` the inclusion, `π : D → Z` the projection, and
`p = c₁(O_D(1)) ∈ H²(D; ℚ)` the rational first Chern class of `O_D(1) = (j^* O_{X̃}(D))^∨`.
Singular cohomology is rational singular cohomology of complex points, with `H^a(-; ℚ) = 0` for
`a < 0`. For every real-manifold structure and Tau Ceti homological orientation of `D(ℂ)` and
`X̃(ℂ)` whose fundamental classes realize the canonical complex orientations `chartLocalClass`
(which exist by `complexChartTauOrientation`), for every integer `k`, every `l` with
`0 ≤ l ≤ r - 2`, and every `γ ∈ H^{k - 2l - 2}(Z; ℚ)`, the codimension-one complex-oriented
Gysin map `j_*` and restriction `j^*` satisfy `j^*(j_*(p^l ∪ π^* γ)) = -(p^{l+1} ∪ π^* γ)` in
`H^k(D; ℚ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection"]
theorem exceptional_gysin_self_intersection
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    (hX : «def.projective_variety» X fX)
    [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    (I : X.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [ConnectedSpace I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let jOver : YD ⟶ YB :=
      Over.homMk I.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
    let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      I.exceptionalDivisor.subschemeMap I I.blowUpπ (I.le_map_comap I.blowUpπ)
    let πOver : YD ⟶ YZ := Over.homMk πSch (by
      dsimp [YZ, YD, πSch]
      exact I.exceptionalDivisor.subschemeMap_subschemeι_assoc I I.blowUpπ
        (I.le_map_comap I.blowUpπ) fX)
    letI : AlgebraicGeometry.IsIntegral X := hX.1
    letI : IsProjective YX.hom := hX.2
    letI : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
    letI : SmoothOfRelativeDimension n YB.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
    letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
    letI : IsClosedImmersion jOver.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    letI : T2Space (ComplexPoint YB) := IsProjective.complexPoint_t2Space (X := YB)
    letI : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace (X := YB)
    let hjClosed : Topology.IsClosedEmbedding (Point.continuousMap jOver) :=
      ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOver
    letI : T2Space (ComplexPoint YD) := hjClosed.isEmbedding.t2Space
    letI : CompactSpace (ComplexPoint YD) := hjClosed.compactSpace
    letI : SecondCountableTopology (ComplexPoint YB) :=
      generalAnalyticLineBundle_finite_type_second_countable YB
    letI : SecondCountableTopology (ComplexPoint YD) :=
      hjClosed.isEmbedding.secondCountableTopology
    let TZ : TopCat.{0} := TopCat.of (ComplexPoint YZ)
    let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
    let TB : TopCat.{0} := TopCat.of (ComplexPoint YB)
    let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let E := I.exceptionalDivisor
    let hInv : E.IsInvertible := Scheme.IdealSheafData.blowUp.isInvertible_comap_π I
    let hCart : E.IsEffectiveCartier :=
      (E.isEffectiveCartier_iff).2 (fun x => by
        obtain ⟨U, hxU, g, hg, hspan⟩ := hInv x
        refine ⟨U, hxU, g, ?_, hspan⟩
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro y hy
        exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
    let O1 := cartierDivisorRestrictedBundle E hCart
    let p : Cohomology ℚ TD 2 :=
      (integralToRationalCohomology TD 2)
        (algebraicLineBundleFirstChernClass YD (n - 1) O1)
    let pPow := localTrivRationalCohomologyPowers TD p
    let Hq (T : TopCat.{0}) (m : ℤ) : ModuleCat ℚ :=
      if _h : 0 ≤ m then Cohomology ℚ T m.toNat else ModuleCat.of ℚ PUnit
    let pullMap {T₁ T₂ : TopCat.{0}} (f : T₁ ⟶ T₂) (m : ℤ) :
        (Hq T₂ m : Type) →ₗ[ℚ] (Hq T₁ m : Type) :=
      if hm : 0 ≤ m then
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm).symm).hom.comp
          ((cohomologyMap ℚ m.toNat f).comp
            (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm)).hom)
      else 0
    let mulPPow (t : ℕ) (m : ℤ) (x : (Hq TD m : Type)) :
        (Hq TD (2 * (t : ℤ) + m) : Type) :=
      if hm : 0 ≤ m then
        let xm : Cohomology ℚ TD m.toNat :=
          (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm)).hom x
        let h2m : 0 ≤ 2 * (t : ℤ) + m := by omega
        let res : Cohomology ℚ TD (2 * (t : ℤ) + m).toNat :=
          if ht : t = 0 then
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega)) xm
          else
            let pow : Cohomology ℚ TD (2 * t) :=
              Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega)) (pPow (t - 1))
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega))
              (rationalCohomologyCupOnHC TD (2 * t) m.toNat pow xm)
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left h2m).symm).hom res
      else 0
    let nD : ℕ := 2 * (n - 1)
    let nB : ℕ := 2 * n
    ∀ (chartD : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD))
      (oD : @TauCeti.HomologicalOrientation (ComplexPoint YD) (Fin nD → ℝ)
        inferInstance inferInstance inferInstance inferInstance inferInstance chartD nD)
      (hoD : letI := chartD
        ∀ (y : ComplexPoint YD)
          (φ : OpenPartialHomeomorph (ComplexPoint YD) (Fin (n - 1) → ℂ)),
          φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (n - 1) → ℂ) ω (ComplexPoint YD) →
          ∀ hy : y ∈ φ.source,
            (relativeHomologyProjection ℤ (pointComplementPair y) nD).hom
              ((TauCeti.uliftIntHomologyIso TD nD).hom
                (oD.fundamentalClass (Module.finrank_fin_fun ℝ))) =
              chartLocalClass (n - 1) φ y hy)
      (chartB : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB))
      (oB : @TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin nB → ℝ)
        inferInstance inferInstance inferInstance inferInstance inferInstance chartB nB)
      (hoB : letI := chartB
        ∀ (y : ComplexPoint YB)
          (φ : OpenPartialHomeomorph (ComplexPoint YB) (Fin n → ℂ)),
          φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω (ComplexPoint YB) →
          ∀ hy : y ∈ φ.source,
            (relativeHomologyProjection ℤ (pointComplementPair y) nB).hom
              ((TauCeti.uliftIntHomologyIso TB nB).hom
                (oB.fundamentalClass (Module.finrank_fin_fun ℝ))) =
              chartLocalClass n φ y hy)
      (k : ℤ) (l : ℕ) (hl : l ≤ r - 2)
      (γ : (Hq TZ (k - 2 * (l : ℤ) - 2) : Type)),
      letI : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := chartD
      letI : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB) := chartB
      let πγ : (Hq TD (k - 2 * (l : ℤ) - 2) : Type) :=
        pullMap πTop (k - 2 * (l : ℤ) - 2) γ
      let lhsIn : (Hq TD (k - 2) : Type) :=
        (@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Hq TD) (by ring))).hom
          (mulPPow l (k - 2 * (l : ℤ) - 2) πγ)
      let gysinOut : (Hq TB k : Type) :=
        (@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Hq TB) (by dsimp [nD, nB]; omega))).hom
          (complexOrientedGysinPushforward ℚ nD nB (ComplexPoint YD) (ComplexPoint YB)
            oD oB jTop (k - 2) lhsIn)
      let rhs : (Hq TD k : Type) :=
        -((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Hq TD) (by push_cast; ring))).hom
          (mulPPow (l + 1) (k - 2 * (l : ℤ) - 2) πγ))
      pullMap jTop k gysinOut = rhs := by
  intro YX YZ YB YD jOver πSch πOver hjClosed TZ TD TB jTop πTop E hInv hCart O1 p
    pPow Hq pullMap mulPPow nD nB chartD oD hoD chartB oB hoB k l hl γ πγ
    lhsIn gysinOut rhs
  letI : AlgebraicGeometry.IsIntegral X := hX.1
  letI : IsProjective YX.hom := hX.2
  letI : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
  letI : T2Space (ComplexPoint YB) := IsProjective.complexPoint_t2Space (X := YB)
  letI : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace (X := YB)
  letI : T2Space (ComplexPoint YD) := hjClosed.isEmbedding.t2Space
  letI : CompactSpace (ComplexPoint YD) := hjClosed.compactSpace
  letI : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := chartD
  letI : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB) := chartB
  have hA := codim_two_gysin_self_intersection nD nB 2 even_two (by dsimp [nD, nB]; omega)
    (ComplexPoint YD) (ComplexPoint YB) oD oB jTop hjClosed (k - 2) k
    (by dsimp [nD, nB]; omega) lhsIn
  letI : SmoothOfRelativeDimension n (I.blowUpπ ≫ fX) :=
    AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
  letI : SmoothOfRelativeDimension (n - 1)
      (I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ fX)) := by
    rw [← Category.assoc]
    exact AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  have hB := cartier_divisor_gysin_normal_euler_class (fB := I.blowUpπ ≫ fX) (n := n)
    (blowup_projectivity (X := YX) I).2 I.exceptionalDivisor hCart (by omega)
    chartD oD hoD chartB oB hoB
  have hC := exceptional_gysin_cup_power_shift TD p l (k - 2 * (l : ℤ) - 2) (k - 2) k
    (by ring) (by ring) (by push_cast; ring) πγ
  refine hA.trans ?_
  erw [hB]
  exact hC

end HodgeAtoms
