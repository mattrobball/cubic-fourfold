module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_displacement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_displacement.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_empty_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_germ_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.geometric_untwisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.j_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.j_untwisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.correlator_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.admissible_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_supercomm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.empty.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum

namespace HodgeAtoms

open QRR

/-- The untwisted J-function `J_F(t)` at an admissible input `t` lies on the ordinary genus-zero
Givental cone of `F`, extended to the QRR-admissible coefficient ring `A_F`: it is the point
`z + τ(z) + ∑ (-1)^k φ^a z^(-k-1) ∂F/∂t_k^a (τ)` of the graph of the differential of the descendant
potential at the coordinates `τ` of `t`. -/
@[blueprint "ordinary_j_function_on_cone"]
theorem ordinaryJFunction_mem_cone
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F))
    (deg : Fin L → ℕ) (cls : ∀ i, cohomologyPart F (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart F) (deg i) (cls i))
    (unitIndex : Fin L) (hunit : deg unitIndex = 0) (hone : φ unitIndex = 1)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    letI := qrrRingSupercommutative F 𝒜 pos degx
    letI := qrrRingUniformSpace F 𝒜 pos degx
    letI := qrrRingIsUniformAddGroup F 𝒜 pos degx
    letI := qrrRingIsTopologicalRing F 𝒜 pos degx
    qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ
        ((qrrNormalizedTwist F 𝒜 h𝒜 pos hpos degx ∅ (Finset.notMem_empty 0)
          (fun α => absurd α.2 (Finset.notMem_empty α.1))).jFunction φ deg hφ t) ∈
      (actualGenusZeroGiventalCone F 𝒜 h𝒜 φ deg cls hcls unitIndex hunit hone).2
        (variableRing F 𝒜 pos degx)
        (qrrRingFiltration F 𝒜 pos degx)
        (qrrRing_topologyConditions F 𝒜 pos degx)
        (qrrNovikovExtension F 𝒜 h𝒜 pos degx)
        (qrrNovikovExtension F 𝒜 h𝒜 pos degx).continuous
        (qrrNovikovExtension_grading F 𝒜 h𝒜 pos degx) := by
  classical
  let := smoothOfRelativeDimension_dim F
  let := qrrRingSupercommutative F 𝒜 pos degx
  let := qrrRingUniformSpace F 𝒜 pos degx
  let := qrrRingIsUniformAddGroup F 𝒜 pos degx
  let := qrrRingIsTopologicalRing F 𝒜 pos degx
  let ωF := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.energyOnEffectiveNumericalClasses F.over.hom 𝒜
  let V0 : (∅ : Finset ℤ) → FiniteLocallyFreeSheaf F.scheme :=
    fun α => absurd α.2 (Finset.notMem_empty α.1)
  rw [actualGenusZeroGiventalCone_snd_apply, mem_formalGermGraph_iff]
  refine ⟨ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t,
    ordinaryJFunction_jet_mem_germDisplacements F 𝒜 h𝒜 pos hpos degx φ deg hφ t, ?_⟩
  funext k b
  refine qrr_eq_of_stageProjection_eq F 𝒜 h𝒜 pos hpos degx fun n => ?_
  by_cases hk : 0 ≤ k
  · -- Nonnegative modes: dilaton-shifted input coordinates.
    have hk_eq : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
    have h1 : stageProjection (novikovDegree F) ωF degx pos n
        (qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ t.1 (k.toNat : ℤ) b) =
        loopCoord ωF degx pos φ n (k.toNat : ℤ) b (t.1.1 n) :=
      (stageProjection_qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ t.1 n (k.toNat : ℤ) b).trans
        (loopCoord_def ωF degx pos φ n (k.toNat : ℤ) b (t.1.1 n)).symm
    rw [germGraphPoint_of_nonneg _ _ _ _ _ hk, map_add, ordinaryJFunction_jet_apply, h1,
      stageProjection_qrrLoopCoeffFamily, ← loopCoord_def, qrrNormalizedTwist_jFunction_val]
    conv_rhs => rw [hk_eq]
    rw [loopCoord_jFamily_nonneg F 𝒜 h𝒜 pos hpos degx (Finset.notMem_empty 0) V0 φ deg hφ t.1 t.2 n
      k.toNat b]
    congr 1
    by_cases hk1 : k.toNat = 1
    · have hk1z : k = 1 := by omega
      rw [hk1, hk1z]
      by_cases hbu : b = unitIndex
      · subst hbu
        simp only [and_self, ite_true, map_one]
        rw [← hone, φ.repr_self, Finsupp.single_eq_same, map_one]
      · simp only [hbu, and_false, ite_false, ite_true, map_zero]
        rw [← hone, φ.repr_self, Finsupp.single_eq_of_ne hbu, map_zero]
    · have hk1z : k ≠ 1 := by omega
      simp only [hk1, hk1z, false_and, ite_false, map_zero]
  · -- Negative modes: match `germEvaluation` of left derivatives with `wordSeries` of correlators.
    have hk_neg : k < 0 := lt_of_not_ge hk
    let q : ℕ := (-k - 1).toNat
    have hk_eq : k = -(q : ℤ) - 1 := by omega
    obtain ⟨hb, hcp, hc2⟩ := twistedCorrelators_facts F (Finset.notMem_empty 0) V0 φ deg hφ
    obtain ⟨Dn, hDn⟩ := exists_stage_classes F 𝒜 n h𝒜
    obtain ⟨B, hB_tw⟩ := exists_common_bound Dn (3 * (n + 1))
      (fun m d B => ∀ u ks, B ≤ ∑ i, ks i →
        twistedCorrelators F (Finset.notMem_empty 0) V0 (m + 1) d u ks = 0)
      (fun m d => by
        obtain ⟨b₀, hb₀⟩ := hb (m + 1) d
        exact ⟨b₀ + 1, fun B' hB' u ks hks => hb₀ u ks (by omega)⟩)
    have hB : ∀ m, m ≤ 3 * (n + 1) → ∀ d ∈ Dn, ∀ u ks, B ≤ ∑ i, ks i →
        complexDescendantCorrelator F (m + 1) ks d u = 0 := by
      intro m hm d hd u ks hks
      have h0 := hB_tw B le_rfl m hm d hd u ks hks
      change (qrrTwistedCorrelator F ∅ (Finset.notMem_empty 0) V0 (m + 1) ks).2 d u = 0 at h0
      rw [qrrTwistedCorrelator_empty_eq_C_complexDescendantCorrelator] at h0
      exact Polynomial.C_eq_zero.mp h0
    obtain ⟨hs, h0⟩ := input_coordinates F (novikovDegree F) ωF degx pos φ t.1 t.2 n
    -- Rewrite LHS using `germGraphPoint_of_neg` and `ordinaryJFunction_germEval_stageProjection`.
    rw [germGraphPoint_of_neg _ _ _ _ _ hk_neg, map_sum]
    have hLHS : ∑ a : Fin L, stageProjection (novikovDegree F) ωF degx pos n
          (algebraMap ℂ (variableRing F 𝒜 pos degx)
              (ordinaryDualCoordinates (ordinaryPoincarePairing F)
                (ordinaryPoincarePairing_nondegenerate F) φ a b) *
            (-1 : variableRing F 𝒜 pos degx) ^ (q + deg a) *
            germEvaluation (coordinateLeftDerivative (fun j => (deg (ofLex j).2 : ℤ))
              (toLex (q, a)) (fun m => qrrNovikovExtension F 𝒜 h𝒜 pos degx
                (complexOrdinaryNovikovPotential F (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
                  (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1))
                  (TopologicalSpace.dim F.over.left) 𝒜 h𝒜 (fun j => deg (ofLex j).2)
                  (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩) m)))
              (ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t)) =
        ∑ a : Fin L,
          algebraMap ℂ (Stage ωF degx pos n)
            (ordinaryDualCoordinates (ordinaryPoincarePairing F)
              (ordinaryPoincarePairing_nondegenerate F) φ a b * (-1 : ℂ) ^ deg a) *
          wordSeries (fun l : Fin B × Fin L => (deg l.2 : ℤ)) (3 * (n + 1))
            (fun m w => ∑ d ∈ Dn,
              Ideal.Quotient.mk (filtration ωF degx pos n)
                (polyMonomial
                  (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses F.over.hom)
                  degx 0 d) *
              algebraMap ℂ (Stage ωF degx pos n)
                (complexDescendantCorrelator F (m + 1)
                  (Fin.snoc (α := fun _ => ℕ) (fun j => ((w j).1 : ℕ)) q) d
                  (fun j => φ ((Fin.snoc (α := fun _ => Fin L)
                    (fun j => (w j).2) a : Fin (m + 1) → Fin L) j))))
            (fun l => ((-1 : ℤ) ^ (l.1 : ℕ)) •
              loopCoord ωF degx pos φ n ((l.1 : ℕ) : ℤ) l.2 (t.1.1 n)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_mul, AlgHom.commutes, map_pow, map_neg, map_one,
        Nat.add_comm q (deg a), pow_add,
        ← mul_assoc, mul_assoc (_ * (-1 : Stage ωF degx pos n) ^ deg a),
        ordinaryJFunction_germEval_stageProjection F 𝒜 h𝒜 pos hpos degx φ deg cls hcls hφ t
          n q a Dn hDn B hB]
      rw [map_mul, map_pow, map_neg, map_one]
    -- Rewrite RHS using `loopCoord_jStage_neg`, `twistCohomologyClass_empty`, and `wordSeries_sum_mul`.
    rw [stageProjection_qrrLoopCoeffFamily, ← loopCoord_def, qrrNormalizedTwist_jFunction_val,
      jFamily_def]
    conv_rhs => rw [hk_eq]
    rw [loopCoord_jStage_neg (novikovDegree F) ωF degx pos φ deg (even_novikovDegree F) n
      (stage_isSuperParity F 𝒜 pos degx n) _ hcp hc2 _ _ _ _
      (loopCoord_mem_stageParity F (novikovDegree F) ωF degx pos φ deg hφ t.1.1 t.2.2.1 n)
      (stageSmall ωF degx pos n) (3 * (n + 1))
      (stageSmall_prod degx pos (fun d e => map_add _ d e)
        (ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜).1 n) hs Dn
      (fun d hd => monomial_eq_zero_of_energy ωF degx pos n d
        (not_lt.mp fun h => hd ((hDn d).mpr h))) B (hB_tw B le_rfl) q b (h0 q b)]
    refine hLHS.trans ?_
    rw [← wordSeries_sum_mul (3 * (n + 1)) (Finset.univ : Finset (Fin L))
      (fun a => algebraMap ℂ (Stage ωF degx pos n)
        (ordinaryDualCoordinates (ordinaryPoincarePairing F)
          (ordinaryPoincarePairing_nondegenerate F) φ a b * (-1 : ℂ) ^ deg a))
      (fun a x => Algebra.commutes _ x)]
    congr 1
    funext m w
    simp only [twistCohomologyClass_empty, Polynomial.natDegree_one, zero_add,
      Finset.sum_range_one, Polynomial.coeff_one, ↓reduceIte, one_mul, Polynomial.monomial_zero_left,
      dualVectors_repr_eq_ordinaryDualCoordinates]
    have hcor_simp : ∀ (d : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses F.over.hom)
        (a : Fin L),
        twistedCorrelators F (Finset.notMem_empty 0) V0 (m + 1) d
          (fun j => φ ((Fin.snoc (α := fun _ => Fin L) (fun j => (w j).2) a : Fin (m + 1) → Fin L) j))
          (Fin.snoc (α := fun _ => ℕ) (fun j => ((w j).1 : ℕ)) q) =
        Polynomial.C (complexDescendantCorrelator F (m + 1)
          (Fin.snoc (α := fun _ => ℕ) (fun j => ((w j).1 : ℕ)) q) d
          (fun j => φ ((Fin.snoc (α := fun _ => Fin L) (fun j => (w j).2) a : Fin (m + 1) → Fin L) j))) :=
      fun d a => qrrTwistedCorrelator_empty_eq_C_complexDescendantCorrelator F (m + 1) _ d _
    simp_rw [hcor_simp, map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_C,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    let Qd : Stage ωF degx pos n := Ideal.Quotient.mk (filtration ωF degx pos n)
      (polyMonomial
        (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses F.over.hom)
        degx 0 d)
    let c1 : ℂ := ordinaryDualCoordinates (ordinaryPoincarePairing F)
      (ordinaryPoincarePairing_nondegenerate F) φ a b
    let c2 : ℂ := complexDescendantCorrelator F (m + 1)
      (Fin.snoc (α := fun _ => ℕ) (fun j => ((w j).1 : ℕ)) q) d
      (fun j => φ ((Fin.snoc (α := fun _ => Fin L) (fun j => (w j).2) a : Fin (m + 1) → Fin L) j))
    change (algebraMap ℂ (Stage ωF degx pos n) c1 * (-1 : Stage ωF degx pos n) ^ deg a) *
        (Qd * algebraMap ℂ (Stage ωF degx pos n) c2) =
      Qd * ((-1 : Stage ωF degx pos n) ^ deg a *
        (algebraMap ℂ (Stage ωF degx pos n) c1 * algebraMap ℂ (Stage ωF degx pos n) c2))
    have hneg : (-1 : Stage ωF degx pos n) ^ deg a =
        algebraMap ℂ (Stage ωF degx pos n) ((-1 : ℂ) ^ deg a) := by
      rw [map_pow, map_neg, map_one]
    rw [hneg, ← map_mul, ← mul_assoc, Algebra.commutes (c1 * (-1 : ℂ) ^ deg a) Qd, mul_assoc,
      mul_comm c1 ((-1 : ℂ) ^ deg a), map_mul, mul_assoc]

end HodgeAtoms
