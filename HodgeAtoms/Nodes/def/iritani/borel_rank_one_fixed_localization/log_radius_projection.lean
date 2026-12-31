module

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.stage_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

public section
open CategoryTheory
namespace HodgeAtoms

/-- The projection from a product with the real log-radius action induces
an isomorphism of graded Borel cohomology. -/
theorem borelLogRadiusProjection_bijective
    (K : Type) [CommRing K] [MulAction ℂˣ ℝ] [ContinuousSMul ℂˣ ℝ]
    (hact : ∀ (t : ℂˣ) (r : ℝ), t • r = Real.log ‖(t : ℂ)‖ + r)
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    Function.Bijective (borelCohomologyRingPullback (R := K)
      (ContinuousMap.snd : C(ℝ × Y, Y)) (fun _ _ => rfl)) := by
  classical
  let f := (ContinuousMap.snd : C(ℝ × Y, Y))
  have hf : ∀ (t : ℂˣ) (x : ℝ × Y), f (t • x) = t • f x := fun _ _ => rfl
  have stage (k : ℕ) : ∃ e : ContinuousMap.HomotopyEquiv (borelApproximation (ℝ × Y) k)
        (borelApproximation Y k), TopCat.ofHom e.toFun = borelApproximationMap f hf k := by
    let E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)
    let ρ : E → ℝ := fun e => Real.log ‖e.val‖
    have hc : Continuous ρ :=
      (continuous_norm.comp continuous_subtypeVal).log (fun e => norm_ne_zero_iff.mpr e.prop)
    have ht (t : ℂˣ) (e : E) : ρ (t • e) = Real.log ‖(t : ℂ)‖ + ρ e := by
      change Real.log ‖(t : ℂ) • e.val‖ = _
      rw [norm_smul, Real.log_mul (norm_ne_zero_iff.mpr (Units.ne_zero t))
        (norm_ne_zero_iff.mpr e.prop)]
    let a : E × (ℝ × Y) → ℝ := fun p => p.2.1 - ρ p.1
    have ha : Continuous a := (continuous_fst.comp continuous_snd).sub (hc.comp continuous_fst)
    have ra : ∀ p q : E × (ℝ × Y), MulAction.orbitRel ℂˣ _ p q → a p = a q := by
      rintro p q ⟨t, rfl⟩
      change t • q.2.1 - ρ (t • q.1) = q.2.1 - ρ q.1
      rw [hact, ht, add_sub_add_left_eq_sub]
    let d : C(borelApproximation (ℝ × Y) k, ℝ) :=
      ⟨Quotient.lift a ra, ha.quotient_lift ra⟩
    let b : C((E × Y) × ℝ, borelApproximation (ℝ × Y) k) :=
      ⟨fun p => TauCeti.BalancedProduct.mk ℂˣ p.1.1 (p.2 + ρ p.1.1, p.1.2),
        continuous_quotient_mk'.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.add (hc.comp (continuous_fst.comp continuous_fst))).prodMk
            (continuous_snd.comp continuous_fst)))⟩
    have rb : ∀ p q : E × Y, MulAction.orbitRel ℂˣ _ p q → b.curry p = b.curry q := by
      rintro p q ⟨t, rfl⟩
      ext r
      change TauCeti.BalancedProduct.mk ℂˣ (t • q.1) (r + ρ (t • q.1), t • q.2) =
        TauCeti.BalancedProduct.mk ℂˣ q.1 (r + ρ q.1, q.2)
      apply TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
      refine ⟨t, rfl, Prod.ext ?_ rfl⟩
      change t • (r + ρ q.1) = r + ρ (t • q.1)
      rw [hact, ht, add_left_comm]
    let j : C(borelApproximation Y k, C(ℝ, borelApproximation (ℝ × Y) k)) :=
      ⟨Quotient.lift b.curry rb, b.curry.continuous.quotient_lift rb⟩
    let p := borelApproximationMap f hf k
    have pmk (e : E) (y : ℝ × Y) :
        p (TauCeti.BalancedProduct.mk ℂˣ e y) = TauCeti.BalancedProduct.mk ℂˣ e y.2 :=
      borelApproximationMap_mk f hf k e y
    let e : borelApproximation (ℝ × Y) k ≃ₜ borelApproximation Y k × ℝ :=
      { toFun := fun x => (p x, d x)
        invFun := j.uncurry
        continuous_toFun := p.hom.continuous.prodMk d.continuous
        continuous_invFun := j.uncurry.continuous
        left_inv := by
          intro x
          refine TauCeti.BalancedProduct.ind (fun e y => ?_) x
          change j (p (TauCeti.BalancedProduct.mk ℂˣ e y)) (y.1 - ρ e) = _
          rw [pmk]
          change TauCeti.BalancedProduct.mk ℂˣ e (y.1 - ρ e + ρ e, y.2) =
            TauCeti.BalancedProduct.mk ℂˣ e y
          rw [sub_add_cancel]
        right_inv := by
          rintro ⟨x, r⟩
          refine TauCeti.BalancedProduct.ind (fun e y => ?_) x
          change (p (TauCeti.BalancedProduct.mk ℂˣ e (r + ρ e, y)), r + ρ e - ρ e) =
            (TauCeti.BalancedProduct.mk ℂˣ e y, r)
          rw [pmk, add_sub_cancel_right]
          rfl }
    refine ⟨e.toHomotopyEquiv.trans
      (ContinuousMap.HomotopyEquiv.prodContractibleAt (borelApproximation Y k) (0 : ℝ)).symm, ?_⟩
    ext x
    exact ContinuousMap.HomotopyEquiv.prodContractibleAt_symm_apply (0 : ℝ) (e x)
  exact borelPullback_bijective_of_stageHomotopyEquiv K f hf stage

end HodgeAtoms
