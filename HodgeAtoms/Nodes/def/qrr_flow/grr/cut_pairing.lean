module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_flow.diagonal_pairing
public import HodgeAtoms.Nodes.«def».qrr_flow.koszul_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration_eq_mixed_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.rational_span
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.change_coeff
import Mathlib.LinearAlgebra.Multilinear.Curry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.reorder
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.complex_trace
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.complex_dual
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.rational_pull
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.base_change_test
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_multilinear
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped DirectSum
namespace HodgeAtoms
open QRR

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)

/-- Complex diagonal contraction of two ordered evaluation cycles. -/
theorem qrrFlowGRRCutPairing (Y : SmoothProjectiveComplexVariety) (s : ℕ)
    (I : Finset (Fin s)) (i j : ℤ)
    {J : Type} [Fintype J] [DecidableEq J] (φ : Module.Basis J ℂ (CohomologyRing Y))
    (deg : J → ℕ) (hφ : ∀ k, φ k ∈ DirectSum.summand ℂ (cohomologyPart Y) (deg k))
    (d : Fin (s+1) → ℕ) (a : Fin (s+1) → CohomologyRing Y)
    (ha : ∀ k, a k ∈ DirectSum.summand ℂ (cohomologyPart Y) (d k)) :
    letI : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
    letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
    letI : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
    letI : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
    let P := fun n => TopCat.of (ComplexPoint (schemePower Y.over n))
    let pair := fun (n : ℕ) (k : ℤ)
        (z : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over n).left k))
        (c : Fin n → CohomologyRing Y) =>
      totalMixedKroneckerPairing ℂ (P n) (externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n) c)
        (projectiveCycleClassTotal (schemePower Y.over n) k z)
    ∀ (x : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (I.card+1)).left i))
      (y : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (Iᶜ.card+2)).left j)),
    pair _ _ (qrrFlowGRRCutProduct Y I i j x y) a =
      (-1 : ℤ) ^ inversionCount (fun t : Fin s => (d t.castSucc : ℤ)) I Iᶜ •
        ∑ e : J, (-1 : ℤ) ^ deg e •
          (pair _ i x (Fin.snoc (α := fun _ => CohomologyRing Y)
            (fun t => a (I.orderEmbOfFin rfl t).castSucc) (φ e)) *
           pair _ j y (Fin.cons (α := fun _ => CohomologyRing Y) (dualVectors Y φ e)
             (Fin.snoc (α := fun _ => CohomologyRing Y)
               (fun t => a (Iᶜ.orderEmbOfFin rfl t).castSucc) (a (Fin.last s))))) := by
  classical
  intro P pair x y
  letI : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
  letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
  letI : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
  letI : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
  let C := qrrFlowGRRCutProduct Y I i j x y
  let k := i + j - (TopologicalSpace.dim Y.over.left : ℤ)
  let cl := fun (n : ℕ) (u : ℤ) => projectiveCycleClassTotal (schemePower Y.over n) u
  obtain ⟨M,hM,mq⟩ := qrrFlowGRRExternalTest Y _ (cl (s+1) k C)
  obtain ⟨L,hL,lq⟩ := qrrFlowGRRExternalTest Y _ (cl (I.card+1) i x)
  obtain ⟨R,hR,rq⟩ := qrrFlowGRRExternalTest Y _ (cl (Iᶜ.card+2) j y)
  choose T hT using fun e => qrrFlowGRRMultilinear I (φ e) (dualVectors Y φ e) L R
  let sign : ℤ := (-1 : ℤ) ^ inversionCount (fun t : Fin s => (d t.castSucc : ℤ)) I Iᶜ
  let U := sign • ∑ e : J, (-1 : ℤ) ^ deg e • T e
  have he (v : Fin (s+1) → CohomologyRing Y) :
      U v = sign • ∑ e : J, (-1 : ℤ) ^ deg e •
        (L (Fin.snoc (α := fun _ => CohomologyRing Y)
          (fun t => v (I.orderEmbOfFin rfl t).castSucc) (φ e)) *
         R (Fin.cons (α := fun _ => CohomologyRing Y) (dualVectors Y φ e)
           (Fin.snoc (α := fun _ => CohomologyRing Y)
             (fun t => v (Iᶜ.orderEmbOfFin rfl t).castSucc) (v (Fin.last s))))) := by
    simp only [U, MultilinearMap.smul_apply, MultilinearMap.sum_apply, hT]
  suffices hh : M a = U a by
    rw [he, hM] at hh
    simp only [hL,hR] at hh
    exact hh
  refine qrrFlowGRRBaseChangeTest Y d M U ?_ a ha
  intro b hb ι
  let f := Stack.schemePowerProjTop Y.over (s+1)
  let g := Stack.schemePowerProjTop Y.over (I.card+1)
  let h := Stack.schemePowerProjTop Y.over (Iᶜ.card+2)
  let O := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  let bL : Fin I.card → O := fun t => b (I.orderEmbOfFin rfl t).castSucc
  let bR : Fin (Iᶜ.card+1) → O := Fin.snoc (α := fun _ => O)
    (fun t => b (Iᶜ.orderEmbOfFin rfl t).castSucc) (b (Fin.last s))
  let A := externalCupProduct ℚ _ (fun t : Fin I.card => g t.castSucc) bL
  let B := externalCupProduct ℚ _ (fun t : Fin (Iᶜ.card+1) => h t.succ) bR
  let ev := fun (n : ℕ) (p : ℤ)
      (z : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over n).left p)) =>
    (totalMixedKroneckerPairing ℚ (P n)).flip (cl n p z)
  obtain ⟨u,hu,hcut⟩ := qrrFlowGRRCutTransfer Y s I i j y B
  have hp := qrrFlowGRRRationalPull I f g h (fun t => d t.castSucc)
    (fun t => b t.castSucc) (b (Fin.last s)) (fun t => hb t.castSucc)
  have hb' : Fin.snoc (α := fun _ => O) (fun t => b t.castSucc) (b (Fin.last s)) = b := by
    funext t
    cases t using Fin.lastCases <;> simp
  dsimp only at hp
  rw [hb'] at hp
  have hc := hcut x A (sign • externalCupProduct ℚ _ f b) hp
  let F := L.curryRight (ι ∘ bL)
  let G : CohomologyRing Y →ₗ[ℂ] ℂ :=
    { toFun := fun z => R.curryLeft z (ι ∘ bR)
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have hf : F (ι u) = (ev _ i x (A * ordinaryCohomologyPullback ℚ (g (Fin.last _)).hom u) : ℂ) := by
    have ht : Fin.snoc (α := fun _ => CohomologyRing Y) (ι ∘ bL) (ι u) =
        ι ∘ (Fin.snoc (α := fun _ => O) bL u) := by
      funext t
      cases t using Fin.lastCases <;> simp
    change L (Fin.snoc (α := fun _ => CohomologyRing Y) (ι ∘ bL) (ι u)) = _
    rw [ht, lq]
    change (ev _ i x (externalCupProduct ℚ _ g (Fin.snoc (α := fun _ => O) bL u)) : ℂ) = _
    unfold A
    rw [externalCupProduct_eq_list_prod, externalCupProduct_eq_list_prod, List.ofFn_succ_last,
      List.prod_append]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.prod_singleton]
  have hg : G = (cohomologyForm Y).comp (LinearMap.mulRight ℂ (ι u)) := by
    apply LinearMap.ext_on (qrrFlowGRRComplexSpan Y)
    rintro _ ⟨v, rfl⟩
    have ht : Fin.cons (α := fun _ => CohomologyRing Y) (ι v) (ι ∘ bR) =
        ι ∘ (Fin.cons (α := fun _ => O) v bR) := by
      funext t
      cases t using Fin.cases <;> simp
    change R (Fin.cons (α := fun _ => CohomologyRing Y) (ι v) (ι ∘ bR)) =
      cohomologyForm Y (ι v * ι u)
    rw [ht, rq, qrrFlowGRRComplexTrace, hu]
    change (ev _ j y (externalCupProduct ℚ _ h (Fin.cons (α := fun _ => O) v bR)) : ℂ) =
      (ev _ j y (ordinaryCohomologyPullback ℚ (h 0).hom v * B) : ℂ)
    unfold B
    rw [externalCupProduct_eq_list_prod, externalCupProduct_eq_list_prod, List.ofFn_succ,
      List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hd := qrrFlowGRRComplexDual Y φ deg hφ F G (ι u) (fun v => LinearMap.congr_fun hg v)
  have hr : ι ∘ bR = Fin.snoc (α := fun _ => CohomologyRing Y)
      (fun t => ι (b (Iᶜ.orderEmbOfFin rfl t).castSucc)) (ι (b (Fin.last s))) := by
    funext t
    cases t using Fin.lastCases <;> simp [bR]
  have hsign : sign * sign = 1 := by unfold sign; rw [← mul_pow]; simp
  have hm : sign • M (ι ∘ b) = F (ι u) := by
    rw [hf, mq]
    change sign • (ev _ k C (externalCupProduct ℚ _ f b) : ℂ) = _
    rw [← hc, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Rat.cast_mul]
    norm_cast
  rw [he, ← one_smul ℤ (M _), ← hsign, mul_smul, hm, hd, hsign]
  unfold G
  rw [hr]
  rfl

end HodgeAtoms
