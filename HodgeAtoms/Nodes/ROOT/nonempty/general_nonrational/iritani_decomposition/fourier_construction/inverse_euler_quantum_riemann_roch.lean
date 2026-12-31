module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_twisted_j
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_twisted_j.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.clause_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.twist_untwisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_function_on_cone
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_factor.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.index_rank.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (energyOnEffectiveNumericalClasses effectiveNumericalCurveClasses)
open HodgeAtoms.QRR
open scoped DirectSum

namespace HodgeAtoms

/-- Inverse-Euler quantum Riemann-Roch for a smooth connected projective complex variety `F` with
trivial `T = ℂ^×`-action and a `T`-equivariant vector bundle `V = ⨁_α V_α` with finitely many
nonzero integer weights `α`:

(a) Over the QRR-admissible coefficient ring `A_F` and loop module `H_F` of
`def.qrr_admissible_completion` for any set `x` of formal parameters, and for every admissible
input `t`, the untwisted point `Δ_V⁻¹ J^{tw}_F(t)` lies on the ordinary genus-zero Givental cone
`L_F` of `actual_genus_zero_givental_cone` extended to `A_F`, i.e. equals `J_F(t')` for some
admissible input `t'`.

(b) For the inverse equivariant Euler class `e_T⁻¹` with `e_T(V) = ∏_α (αλ)^{rank V_α} ẽ_α(V_α)`,
over `ℂ[λ, λ⁻¹]` with completion in `(Q, x)` only, the big J-function of the `(V, e_T⁻¹)`-twisted
theory equals the big J-function of the `(V, ẽ_T⁻¹)`-twisted theory after the substitution
`Q^d ↦ Q^d ∏_α (αλ)^{-c₁(V_α) · d}` applied to the Novikov factor of each correlator only, at the
same input `t` with `t|_{Q=x=0} = 0` held fixed, at every finite stage (hence coefficientwise in
`Q^d` and `x`). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch"]
theorem inverseEulerQuantumRiemannRoch
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F))
    (degree : Fin L → ℕ)
    (cls : ∀ i, OrdinaryPiece (ComplexPoint F.over) (degree i))
    (hcls : ∀ i, φ i =
      DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint F.over)) (degree i) (cls i))
    (unitIndex : Fin L) (hunit : degree unitIndex = 0)
    (hone : φ unitIndex = (1 : CohomologyRing F)) :
    (∀ {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
        (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs),
      let tw := qrrNormalizedTwist F 𝒜 h𝒜 pos hpos degx W hW V
      let ord := qrrNormalizedTwist F 𝒜 h𝒜 pos hpos degx ∅ (Finset.notMem_empty 0)
        (fun α => False.elim (Finset.notMem_empty α.1 α.2))
      let hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (degree i) :=
        fun i => by rw [hcls i]; exact DirectSum.lof_mem_summand (degree i) (cls i)
      ∃ t' : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs,
        tw.operator (ord.jFunction φ degree hφ t') = tw.jFunction φ degree hφ t ∧
        letI := qrrRingSupercommutative F 𝒜 pos degx
        letI := qrrRingUniformSpace F 𝒜 pos degx
        letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
        letI := qrrRingIsTopologicalRing F 𝒜 pos degx
        qrrLoopCoeffFamily F 𝒜 pos degx φ degree hφ (ord.jFunction φ degree hφ t') ∈
          (actualGenusZeroGiventalCone F 𝒜 h𝒜 φ degree cls hcls unitIndex hunit hone).2
            (variableRing F 𝒜 pos degx)
            (qrrRingFiltration F 𝒜 pos degx)
            (qrrRing_topologyConditions F 𝒜 pos degx)
            (qrrNovikovExtension F 𝒜 h𝒜 pos degx)
            (qrrNovikovExtension F 𝒜 h𝒜 pos degx).continuous
            (qrrNovikovExtension_grading F 𝒜 h𝒜 pos degx)) ∧
    (∀ {J : Type} [LinearOrder J] (pos : J → ℕ) (_hpos : StrictMono pos) (degx : J → ℤ)
        (t : ∀ n, LaurentLoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (CohomologyRing F) n),
      (hcompat : ∀ n, eulerLoopTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (CohomologyRing F) n (t (n + 1)) = t n) →
      (hpos : ∀ n, t n ∈ laurentLoopStagePositive (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (CohomologyRing F) n) →
      (ht0 : t 0 = 0) →
      ∀ n : ℕ,
        eulerTwistedJStage F 𝒜 h𝒜 pos degx W hW V φ degree
          (fun i => by rw [hcls i]; exact DirectSum.lof_mem_summand (degree i) (cls i)) n (t n)
          (laurentLoopStageAdmissible_of_family (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos t hcompat hpos ht0 n) =
          rescaledNormalizedJStage F 𝒜 h𝒜 pos degx W hW V φ degree
          (fun i => by rw [hcls i]; exact DirectSum.lof_mem_summand (degree i) (cls i)) n (t n)
          (laurentLoopStageAdmissible_of_family (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos t hcompat hpos ht0 n)) := by
  have hcls' : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (degree i) :=
    fun i => by rw [hcls i]; exact DirectSum.lof_mem_summand (degree i) (cls i)
  refine ⟨?_, ?_⟩
  · -- (a) The untwisted point lies on the ordinary genus-zero Givental cone.
    intro J hJ pos hpos degx t
    obtain ⟨t', ht'⟩ := exists_untwisted_input F 𝒜 h𝒜 pos hpos degx W hW V φ degree hcls' t
    refine ⟨t', ht', ?_⟩
    exact ordinaryJFunction_mem_cone F 𝒜 h𝒜 pos hpos degx φ degree cls hcls unitIndex hunit hone
      hcls' t'
  · -- (b) The two big J-functions agree after the Novikov substitution.
    intro J hJ pos _hpos degx t hcompat hpos ht0 n
    have hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
    haveI := hd.choose_spec
    haveI : SecondCountableTopology (ComplexPoint F.over) :=
      @ComplexPoint.secondCountableTopology F.over _ _
        (SmoothOfRelativeDimension.smooth hd.choose F.over.hom)
    have hcorr : (fun m (d : effectiveNumericalCurveClasses F.over.hom) a k =>
        eulerTwistedCorrelator F W hW V m k d a) =
        eulerNormalizationTwistedCorrelator F hW V := by
      funext m d a k
      rw [eulerTwistedCorrelator_def, inverseEulerTwistedCorrelator_snd,
        eulerNormalizationTwistedCorrelator_def]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [eulerTwistedCorrelatorFixedClass_def,
        LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, ← polyInvLambdaToLaurent_def]
      have hvrf : ∀ α : W,
          genusZeroIndexRank F.over hd.choose (V α) β =
            stableMapIndexVirtualRank F m β (V α) := by
        intro α
        rw [genusZeroIndexRank_apply F.over hd.choose (V α) β, stableMapIndexVirtualRank_def]
        dsimp only []
        have hX : (V α).rank (genericPoint F.over.left) =
            (exists_isConstantRank F (V α)).choose :=
          (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).1
            (exists_isConstantRank F (V α)).choose_spec _
        have hchern : ∀ {q c : ℕ} (qeq : q = c)
            (hq : FiniteLocallyFreeSheaf.isConstantRank F.scheme q (V α))
            (hc : FiniteLocallyFreeSheaf.isConstantRank F.scheme c (V α)),
            algebraicVectorBundleFirstChernClass F.over hd.choose q ⟨V α, hq⟩ =
              algebraicVectorBundleFirstChernClass F.over hd.choose c ⟨V α, hc⟩ := by
          intro q c qeq hq hc
          subst qeq
          rfl
        rw [hchern hX (isConstantRank_rank_genericPoint (V α))
          (exists_isConstantRank F (V α)).choose_spec, hX]
      have hmap : AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
          (inverseEulerRankFactor β W V) =
          ∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F m β (V α))) := by
        rw [inverseEulerRankFactor_def]
        change AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
            (LaurentPolynomial.C (∏ α : W, ((α : ℤ) : ℚ) ^
                (-genusZeroIndexRank F.over hd.choose (V α) β)) *
              LaurentPolynomial.T (-∑ α : W, genusZeroIndexRank F.over hd.choose (V α) β)) = _
        simp only [hvrf]
        have key' : ∀ u : ℚ, ∀ v : ℤ,
            AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
                (LaurentPolynomial.C u * LaurentPolynomial.T v) =
              LaurentPolynomial.T v * LaurentPolynomial.C (algebraMap ℚ ℂ u) := by
          intro u v
          show AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
              (AddMonoidAlgebra.single 0 u * AddMonoidAlgebra.single v 1) =
            AddMonoidAlgebra.single v 1 *
              AddMonoidAlgebra.single 0 (algebraMap ℚ ℂ u)
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
            AddMonoidAlgebra.map_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
          rfl
        rw [key']
        have hT : ∀ {s : Finset W} (f : W → ℤ),
            (∏ α ∈ s, LaurentPolynomial.T (f α) : LaurentPolynomial ℂ) =
              (LaurentPolynomial.T (∑ α ∈ s, f α) : LaurentPolynomial ℂ) := by
          intro s f
          induction s using Finset.induction with
          | empty => simp [LaurentPolynomial.T_zero]
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← LaurentPolynomial.T_add]
        have e : algebraMap ℚ ℂ = Rat.castHom ℂ := Subsingleton.elim _ _
        rw [e, Rat.coe_castHom]
        simp only [Rat.cast_prod, Rat.cast_zpow, Rat.cast_intCast]
        have step : (∏ α : W, LaurentPolynomial.C (((α : ℤ) : ℂ) ^ (-(stableMapIndexVirtualRank F m β (V α)))) *
              LaurentPolynomial.T (-(stableMapIndexVirtualRank F m β (V α)))) =
            ∏ α : W, equivariantEulerFactor (↑α) (-(stableMapIndexVirtualRank F m β (V α))) := by
          refine Finset.prod_congr rfl fun α _ => ?_
          rw [equivariantEulerFactor_def]
        rw [← step, Finset.prod_mul_distrib, ← map_prod, hT,
          Finset.sum_neg_distrib, mul_comm]
      rw [hmap]
    rw [eulerTwistedJStage_def, rescaledNormalizedJStage_def, hcorr]
    exact eulerNormalization_clauseOne F 𝒜 pos degx W hW V φ degree n (t n)

end HodgeAtoms
