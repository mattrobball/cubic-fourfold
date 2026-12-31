module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.negative_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixedEulerJTerm_finite_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_moments
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_coordinates
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical
/-- An integer power of the moving cotangent cap still pairs only with words of even total degree. -/
theorem bigJFixed_leg_parity :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ {N : ℕ} (b : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (δ : Fin N → ℕ), (∀ i k, k ≠ δ i → (b i) k = 0) →
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        ∀ (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ), IsBigJFixedInverse Y b D →
        ∀ (m : ℕ) (d : Γ), (d ≠ 0 ∨ 3 ≤ m+1) → ∀ idx k l,
          D m d idx k l ≠ 0 → Even (∑ i, δ (idx i)) := by
  intro Y instY
  intro N b δ hb Γ D hD m d hd idx k l hne
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
  by_contra hEven
  have hodd : Odd (∑ i, δ (idx i)) := Nat.not_even_iff_odd.mp hEven
  have hPoly : ∀ {A : TopCat.{0}} [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
      (htriv : ∀ (g : ℂˣ) (x : A), g • x = x)
      (ev : Fin (m + 1) → C(A, ComplexPoint Y.over))
      (he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u) (l' v : ℕ), Even v →
      (((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A htriv).symm
          (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (b (idx i)))).prod).coeff l') v = 0 := by
    intro A _ _ htriv ev he l' v hv
    set fac : Fin (m + 1) → Polynomial (OrdinaryCohomologyRing A ℂ) := fun i =>
      (borelTrivialActionPolynomialEquiv A htriv).symm
        (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (b (idx i))) with hfacdef
    set P : Polynomial (OrdinaryCohomologyRing A ℂ) := (List.ofFn fac).prod with hPdef
    have hfact : ∀ (i : Fin (m + 1)) (l'' : ℕ),
        ordinaryCohomologyParity A ((fac i).coeff l'') =
          (-1 : ℂ) ^ (δ (idx i)) • ((fac i).coeff l'') :=
      fun i l'' => bigJFixed_restrict_parity htriv (ev i) (he i) (b (idx i)) (δ (idx i))
        (hb (idx i)) l''
    have hmap : ∀ i : Fin (m + 1),
        Polynomial.map (ordinaryCohomologyParity A).toRingEquiv.toRingHom (fac i) =
          (-1 : ℂ) ^ (δ (idx i)) • fac i := by
      intro i
      refine Polynomial.ext fun l'' => ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_smul]
      exact hfact i l''
    have haddcomp : ∀ (u₁ u₂ : OrdinaryCohomologyRing A ℂ) (w : ℕ),
        (u₁ + u₂) w = u₁ w + u₂ w :=
      fun u₁ u₂ w => DirectSum.add_apply u₁ u₂ w
    have hsmulcomp : ∀ (s : ℂ) (u : OrdinaryCohomologyRing A ℂ) (w : ℕ),
        (s • u) w = s • u w :=
      fun s u w => DirectSum.smul_apply s u w
    have hnegcomp : ∀ (u : OrdinaryCohomologyRing A ℂ) (w : ℕ), (-u) w = -(u w) :=
      fun u w => DFinsupp.neg_apply u w
    have hzerocomp : ∀ w : ℕ, (0 : OrdinaryCohomologyRing A ℂ) w = 0 :=
      fun w => DirectSum.zero_apply w
    have hθcomp : ∀ (y : OrdinaryCohomologyRing A ℂ) (w : ℕ),
        (ordinaryCohomologyParity A y) w = (-1 : ℂ) ^ w • y w := by
      intro y w
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero, hzerocomp, smul_zero]
      | add y z hy hz =>
        rw [map_add, haddcomp, haddcomp, hy, hz, smul_add]
      | of n a =>
        rw [ordinaryCohomologyParity_of]
        by_cases hwn : w = n
        · subst hwn
          rw [hsmulcomp, DirectSum.of_eq_same]
        · rw [hsmulcomp, DirectSum.of_eq_of_ne _ _ _ hwn, smul_zero, smul_zero]
    have hlist : ∀ l : List (Fin (m + 1)),
        ((l.map fac).prod).map (ordinaryCohomologyParity A).toRingEquiv.toRingHom =
          (-1 : ℂ) ^ ((l.map fun i => δ (idx i)).sum) • (l.map fac).prod := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [Polynomial.map_mul, hmap i, ih, pow_add, smul_mul_assoc, mul_smul_comm, ← mul_smul]
    have hprod : Polynomial.map (ordinaryCohomologyParity A).toRingEquiv.toRingHom P = -P := by
      have hPeq : P = ((List.finRange (m + 1)).map fac).prod := by
        rw [hPdef, List.ofFn_eq_map]
      have hsumEq : ((List.finRange (m + 1)).map fun i => δ (idx i)).sum =
          ∑ i, δ (idx i) := by
        rw [← List.ofFn_eq_map, List.sum_ofFn]
      rw [hPeq, hlist, hsumEq, hodd.neg_one_pow, neg_one_smul]
    have hcoeff : ordinaryCohomologyParity A (P.coeff l') = -(P.coeff l') := by
      have hc := congrArg (fun q : Polynomial (OrdinaryCohomologyRing A ℂ) => q.coeff l') hprod
      rw [Polynomial.coeff_map, Polynomial.coeff_neg] at hc
      exact hc
    have hcomp := hθcomp (P.coeff l') v
    rw [hcoeff, hv.neg_one_pow, one_smul] at hcomp
    rw [hnegcomp] at hcomp
    have hsum : (P.coeff l') v + (P.coeff l') v = 0 := by
      have h := congrArg (fun w => w + (P.coeff l') v) hcomp.symm
      simpa using h
    have h2smul : (2 : ℂ) • (P.coeff l') v = 0 := by
      have h2eq : (2 : ℂ) • (P.coeff l') v = (P.coeff l') v + (P.coeff l') v := by
        rw [show (2 : ℂ) = 1 + 1 from by norm_num, add_smul, one_smul]
      rw [h2eq]
      exact hsum
    rcases smul_eq_zero.mp h2smul with h2 | h0
    · exact absurd h2 (by norm_num)
    · exact h0
  apply hne
  have hD' := (IsBigJFixedInverse_iff Y b D).mp hD m d hd
  obtain ⟨h, hDsum, hj⟩ := hD'
  rw [hDsum idx k l]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨bsub, R, _hP1, actS, _hactS, mm, E, r1, r0, _hNat, _hRanks, _hv, _hC, I, x, L, coeff,
    chi, _hCoh, _hMark, _hChar, _hCoeff, summand, hcap, hpsi⟩ := hj j
  rw [hcap idx k l]
  apply Finset.sum_eq_zero
  intro c _
  split_ifs with hnil
  · rfl
  · obtain ⟨psi, _hpsieq, proper, U, pi, hc, he, hform⟩ := hpsi c hnil
    have hBettiOdd : ∀ (w : LocalizedEquivariantChow
          (trivialEquivariantDMStack (I c).stack (I c).isDM 1)) (v : ℕ), Odd v →
        (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper pi hc coeff w) v = 0 := by
      intro w v hv
      have haddcomp2 : ∀ (u₁ u₂ : DirectSum ℕ (fun v => LaurentPolynomial ℂ ⊗[ℚ]
            (AlgebraicTopology.Singular.Homology ℚ (complexAlgebraicSpaceRealization.obj U) v : Type))) (w : ℕ),
          (u₁ + u₂) w = u₁ w + u₂ w :=
        fun u₁ u₂ w => DirectSum.add_apply u₁ u₂ w
      have hsmulcomp2 : ∀ (s : LaurentPolynomial ℂ) (u : DirectSum ℕ (fun v =>
            LaurentPolynomial ℂ ⊗[ℚ]
            (AlgebraicTopology.Singular.Homology ℚ (complexAlgebraicSpaceRealization.obj U) v : Type))) (w : ℕ),
          (s • u) w = s • u w :=
        fun s u w => DirectSum.smul_apply s u w
      have hwmem : w ∈ Submodule.span (Localization (equivariantChowDenominators.{0} 1))
          (Set.range fun p : LocalizedTrivialActionBettiIndex 1 (I c).stack =>
            localizedHomogeneousChowClass (trivialEquivariantDMStack (I c).stack (I c).isDM 1)
              (p.2.1 : ℤ)
              (trivialEquivariantChowLift 1 (I c).stack (I c).isDM p.1.2 p.2.1 p.2.2)) := by
        rw [localizedTrivialActionBettiGeneration 1 (I c).stack (I c).isDM proper]
        exact Submodule.mem_top
      induction hwmem using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨p, rfl⟩ := hw
        dsimp only
        rw [localizedTrivialActionBettiCycleClass_lift 1 (I c).stack (I c).isDM proper pi hc
          coeff p.1.2 p.2.1 p.2.2]
        have hvne : v ≠ 2 * p.2.1 := by
          obtain ⟨t, ht⟩ := hv
          omega
        exact DirectSum.of_eq_of_ne _ _ _ hvne
      | zero => simp
      | add x y _hx _hy ihx ihy =>
        rw [map_add, haddcomp2, ihx, ihy, add_zero]
      | smul a x _hx ihx =>
        rw [localizedTrivialActionBettiCycleClass_smul 1 (I c).stack (I c).isDM proper pi hc
          coeff a x, hsmulcomp2, ihx, smul_zero]
    letI : MulAction ℂˣ (complexAlgebraicSpaceRealization.obj U) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (complexAlgebraicSpaceRealization.obj U))
    letI : ContinuousSMul ℂˣ (complexAlgebraicSpaceRealization.obj U) :=
      trivialTorusAction_continuousSMul (complexAlgebraicSpaceRealization.obj U)
    rw [hform idx k l]
    refine bigJFixed_componentScalar_eq_zero_of _ _ _ (fun v hv => hBettiOdd _ v hv)
      (fun v l' hv => ?_)
    exact hPoly (fun _ _ => rfl) _ he l' v hv

end HodgeAtoms
