module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.homogeneous_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.dual_degree
import Mathlib.Data.List.OfFn
public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

open scoped Classical

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)

set_option backward.isDefEq.respectTransparency false

/-- Contraction of two arbitrary cycles on powers of a smooth projective
target along one common coordinate, with homogeneous external insertions. -/
@[blueprint "HodgeAtoms.trrCutProduct_pairing"]
theorem trrCutProduct_pairing
    (Y : SmoothProjectiveComplexVariety)
    (s : ℕ) (I : Finset (Fin s)) (i j : ℤ)
    (da db dc : ℕ) (d : Fin s → ℕ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    letI : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
    letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
    letI : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
    letI : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
    let pair := fun (n : ℕ) (k : ℤ)
        (z : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over n).left k))
        (α : Fin n → ⨁ r : ℕ, H r) =>
      totalMixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n)))
        (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α)
        (projectiveCycleClassTotal (schemePower Y.over n) k z)
    ∀ (x : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (I.card + 2)).left i))
      (y : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (Iᶜ.card + 3)).left j)),
    ∀ (a : H da) (b : H db) (c : H dc) (γ : (i : Fin s) → H (d i))
      {ι : Type} [Fintype ι] [DecidableEq ι] (T : Module.Basis ι ℚ (⨁ r : ℕ, H r)) (Tdual : ι → ⨁ r : ℕ, H r),
      (∀ e, ∃ r, ∃ x : H r, T e = DirectSum.of H r x) →
      (∀ e f, integral (Tdual e * T f) = if e = f then 1 else 0) →
      let γH : Fin s → ⨁ r : ℕ, H r := fun i => DirectSum.of H (d i) (γ i)
      let J := Iᶜ
      let eI := I.orderEmbOfFin rfl
      let eJ := J.orderEmbOfFin rfl
      let sign : ℚ := (-1 : ℚ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ J.filter (· < i), d j))
      pair (s + 3) _ (trrCutProduct Y I i j x y)
          (Fin.cons (DirectSum.of H da a) (Fin.cons (DirectSum.of H db b)
            (Fin.cons (DirectSum.of H dc c) γH))) =
        ∑ e : ι, sign *
            pair (I.card + 2) i x
              (Fin.snoc (α := fun _ => ⨁ r : ℕ, H r)
                (Fin.cons (DirectSum.of H da a) (fun t => γH (eI t))) (T e)) *
            pair (J.card + 3) j y
              (Fin.cons (Tdual e) (Fin.cons (DirectSum.of H db b)
                (Fin.cons (DirectSum.of H dc c) (fun t => γH (eJ t))))) := by
  intro TY H N eQ integral pair x y a b c γ ι _ _ T Tdual _ hdual γH J eI eJ sign
  let : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
  let : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
  let : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
  let : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
  let P := fun n => TopCat.of (ComplexPoint (schemePower Y.over n))
  let ev := fun (n : ℕ) (k : ℤ)
      (z : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over n).left k)) =>
    (totalMixedKroneckerPairing ℚ (P n)).flip
      (projectiveCycleClassTotal (schemePower Y.over n) k z)
  let f := Stack.schemePowerProjTop Y.over (s + 3)
  let g := Stack.schemePowerProjTop Y.over (I.card + 2)
  let h := Stack.schemePowerProjTop Y.over (J.card + 3)
  let α : Fin (s + 3) → ⨁ r, H r := Fin.cons (DirectSum.of H da a)
    (Fin.cons (DirectSum.of H db b) (Fin.cons (DirectSum.of H dc c) γH))
  let αL : Fin (I.card + 1) → ⨁ r, H r :=
    Fin.cons (DirectSum.of H da a) (fun t => γH (eI t))
  let αR : Fin (J.card + 2) → ⨁ r, H r := Fin.cons (DirectSum.of H db b)
    (Fin.cons (DirectSum.of H dc c) (fun t => γH (eJ t)))
  let A := externalCupProduct ℚ _ (fun t : Fin (I.card + 1) => g t.castSucc) αL
  let B := externalCupProduct ℚ _ (fun t : Fin (J.card + 2) => h t.succ) αR
  let C := externalCupProduct ℚ _ f α
  let m := ∑ i ∈ I, d i * (db + dc + ∑ j ∈ J.filter (· < i), d j)
  obtain ⟨u, hu, hcut⟩ := trrCutProduct_transfer Y s I i j y B
  have hc := hcut x A (((-1 : ℤ) ^ m) • C)
    (trrCutProduct_pull I f g h da db dc d a b c γ)
  let F : (⨁ r, H r) →ₗ[ℚ] ℚ := (ev _ i x).comp ((LinearMap.mulLeft ℚ A).comp
    (ordinaryCohomologyPullback ℚ (g (Fin.last _)).hom).toLinearMap)
  have hf (v : ⨁ r, H r) : F v = pair _ i x (Fin.snoc (α := fun _ => ⨁ r, H r) αL v) := by
    change ev _ i x (A * ordinaryCohomologyPullback ℚ (g (Fin.last _)).hom v) =
      ev _ i x (externalCupProduct ℚ _ g (Fin.snoc (α := fun _ => ⨁ r, H r) αL v))
    apply congrArg (ev _ i x)
    unfold A
    rw [externalCupProduct_eq_list_prod, externalCupProduct_eq_list_prod]
    conv_rhs => rw [List.ofFn_succ_last, List.prod_append]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.prod_singleton]
  have hg (v : ⨁ r, H r) : integral (v * u) = pair _ j y (Fin.cons v αR) := by
    rw [hu]
    change ev _ j y (ordinaryCohomologyPullback ℚ (h 0).hom v * B) =
      ev _ j y (externalCupProduct ℚ _ h (Fin.cons v αR))
    apply congrArg (ev _ j y)
    unfold B
    rw [externalCupProduct_eq_list_prod, externalCupProduct_eq_list_prod]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]
  change ev _ _ (trrCutProduct Y I i j x y) (((-1 : ℤ) ^ m) • C) = F u at hc
  rw [map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hc
  have hs : sign * sign = 1 := by
    change (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1
    rw [← mul_pow]; simp
  have he : pair _ _ (trrCutProduct Y I i j x y) α = sign * F u := by
    rw [← hc, ← mul_assoc]
    change _ = sign * sign * _
    rw [hs, one_mul]
    rfl
  rw [he, basis_expansion Y T Tdual hdual u, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_eq_mul, hf, hg, mul_comm (pair _ j y _), ← mul_assoc]

end HodgeAtoms
