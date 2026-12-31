module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.novikov_coeff_map
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Left partial derivative on `NovikovSeries (SuperMvPowerSeries p id) D e`, constructed
coefficientwise from `pderiv` composed with `twist` on odd variables, together with its
Fourier coefficient formula, twisted Leibniz rule, and action on constants and variables. -/
theorem exists_novikovLeftDeriv
    {D K A : Type} [AddCommMonoid D] [LinearOrder K] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite) :
    ∃ D_L : K → 𝒮(p, e, A) →ₗ[A] 𝒮(p, e, A),
      (∀ (a : K) (x : 𝒮(p, e, A)) (d : D),
        (D_L a x).coeff d =
          if p a = 1 then
            SuperMvPowerSeries.twist p (AlgHom.id A A)
              (SuperMvPowerSeries.pderiv p (AlgHom.id A A) a (x.coeff d))
          else SuperMvPowerSeries.pderiv p (AlgHom.id A A) a (x.coeff d)) ∧
      (∀ (a : K) (deg : K → ℤ) (_ : ∀ i, Odd (deg i) ↔ p i = 1) (x : 𝒮(p, e, A)) (d : D) (m : K →₀ ℕ),
        ((D_L a x).coeff d).coeff m =
          ((fourierLeftBulkCoefficient deg a m : ℤ) : A) * ((x.coeff d).coeff (m + Finsupp.single a 1))) ∧
      (∀ (a : K) (x y : 𝒮(p, e, A)),
        D_L a (x * y) = D_L a x * y +
          (if p a = 1 then
            { coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A A) (x.coeff d)
              finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
                ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ }
          else x) * D_L a y) ∧
      (∀ (a : K) (d : D) (c : A),
        D_L a (NovikovSeries.single d (SuperMvPowerSeries.C p (AlgHom.id A A) c)) = 0) ∧
      (∀ (a b : K),
        D_L a (NovikovSeries.single (0 : D) (SuperMvPowerSeries.X p (AlgHom.id A A) b)) =
          if b = a then 1 else 0) := by
  let twS (x : SuperMvPowerSeries p (AlgHom.id A A)) :=
    SuperMvPowerSeries.twist p (AlgHom.id A A) x
  have htw_tw : ∀ x : SuperMvPowerSeries p (AlgHom.id A A),
      SuperMvPowerSeries.twist p (AlgHom.id A A)
        (SuperMvPowerSeries.twist p (AlgHom.id A A) x) = x := by
    intro x
    refine SuperMvPowerSeries.ext (funext fun m => ?_)
    rw [SuperMvPowerSeries.coeff_twist, SuperMvPowerSeries.coeff_twist, AlgHom.id_apply,
      AlgHom.id_apply, smul_smul, ← mul_pow]
    simp
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  let dS (a : K) : SuperMvPowerSeries p (AlgHom.id A A) →ₗ[A] SuperMvPowerSeries p (AlgHom.id A A) :=
    if p a = 1 then
      (SuperMvPowerSeries.twist p (AlgHom.id A A)).toLinearMap.comp
        (SuperMvPowerSeries.pderiv p (AlgHom.id A A) a)
    else SuperMvPowerSeries.pderiv p (AlgHom.id A A) a
  have hdS_apply : ∀ a x, dS a x =
      if p a = 1 then twS (SuperMvPowerSeries.pderiv p (AlgHom.id A A) a x)
      else SuperMvPowerSeries.pderiv p (AlgHom.id A A) a x := by
    intro a x
    dsimp only [dS, twS]
    by_cases ha : p a = 1
    · rw [ite_eq_left ha, ite_eq_left ha]; rfl
    · rw [ite_eq_right ha, ite_eq_right ha]
  have hdS_mul : ∀ a x y, dS a (x * y) =
      dS a x * y + (if p a = 1 then twS x else x) * dS a y := by
    intro a x y
    rw [hdS_apply, hdS_apply, hdS_apply]
    by_cases ha : p a = 1
    · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha, ite_eq_left ha,
        SuperMvPowerSeries.pderiv_mul_of_odd ha]
      dsimp only [twS]
      rw [map_add, map_mul, map_mul, htw_tw, add_comm]
    · have ha0 : p a = 0 := (hz2 (p a)).resolve_right ha
      rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha, ite_eq_right ha,
        SuperMvPowerSeries.pderiv_mul_of_even ha0, add_comm]
  let D_L (a : K) : 𝒮(p, e, A) →ₗ[A] 𝒮(p, e, A) :=
    { toFun := fun x =>
        { coeff := fun d => dS a (x.coeff d)
          finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
            ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ }
      map_add' := fun x y => by
        refine NovikovSeries.ext fun d => ?_
        show dS a ((x + y).coeff d) = dS a (x.coeff d) + dS a (y.coeff d)
        rw [NovikovSeries.coeff_add, map_add]
      map_smul' := fun c x => by
        refine NovikovSeries.ext fun d => ?_
        show dS a ((c • x).coeff d) = c • dS a (x.coeff d)
        rw [NovikovSeries.coeff_smul, map_smul] }
  refine ⟨D_L, fun a x d => hdS_apply a (x.coeff d), ?_, ?_, ?_, ?_⟩
  · intro a deg hp x d m
    change (dS a (x.coeff d)).coeff m = _
    rw [hdS_apply]
    have hsq_iff : ∀ u : K →₀ ℕ, OddSquarefree p u ↔ ∀ i, Odd (deg i) → u i ≤ 1 := fun u => by
      rw [TauCeti.oddSquarefree_iff]
      exact forall_congr' fun i => ⟨fun h hi => h ((hp i).mp hi), fun h hi => h ((hp i).mpr hi)⟩
    by_cases hsq : OddSquarefree p (m + Finsupp.single a 1)
    · have hno : ¬ ∃ i, Odd (deg i) ∧ 1 < m i + Finsupp.single a 1 i := by
        rintro ⟨i, hi, hlt⟩
        have hle := (hsq_iff _).mp hsq i hi
        rw [Finsupp.add_apply] at hle
        omega
      rw [fourierLeftBulkCoefficient_def, ite_eq_right hno]
      have hcoeff : (SuperMvPowerSeries.pderiv p (AlgHom.id A A) a (x.coeff d)).coeff m =
          ((m a : A) + 1) * (((-1 : ℤˣ) ^ koszulExponent p m (Finsupp.single a 1)) •
            (x.coeff d).coeff (m + Finsupp.single a 1)) :=
        SuperMvPowerSeries.coeff_pderiv a (x.coeff d) m
      by_cases ha : p a = 1
      · have ha_odd : Odd (deg a) := (hp a).mpr ha
        rw [ite_eq_left ha, ite_eq_left ha_odd]
        dsimp only [twS]
        rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply, hcoeff]
        have hma : m a = 0 := by
          have hle := (hsq_iff _).mp hsq a ha_odd
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle
          omega
        have hswap : koszulExponent p m (Finsupp.single a 1) +
            koszulExponent p (Finsupp.single a 1) m = oddDegree p m := by
          rw [koszulExponent_apply, koszulExponent_apply, oddDegree_apply]
          have hs1 : (Finsupp.single a (1 : ℕ)).sum
              (fun γ n => m.sum fun η k => if η < γ ∧ p γ = 1 ∧ p η = 1 then k * n else 0) =
              m.sum fun η k => if η < a ∧ p a = 1 ∧ p η = 1 then k else 0 := by
            rw [Finsupp.sum_single_index (by simp)]
            apply Finsupp.sum_congr; intro η _; simp
          have hs2 : m.sum (fun γ n => (Finsupp.single a (1 : ℕ)).sum
              fun η k => if η < γ ∧ p γ = 1 ∧ p η = 1 then k * n else 0) =
              m.sum fun γ n => if a < γ ∧ p γ = 1 ∧ p a = 1 then n else 0 := by
            apply Finsupp.sum_congr; intro γ _
            rw [Finsupp.sum_single_index (by simp)]; simp
          rw [hs1, hs2, ← Finsupp.sum_add]
          apply Finsupp.sum_congr
          intro i hi
          have hne : i ≠ a := by intro heq; subst heq; exact Finsupp.mem_support_iff.mp hi hma
          by_cases hi1 : p i = 1
          · rcases lt_trichotomy a i with hlt | heq | hgt
            · simp [ha, hi1, hlt, not_lt.mpr (le_of_lt hlt)]
            · exact absurd heq.symm hne
            · simp [ha, hi1, hgt, not_lt.mpr (le_of_lt hgt)]
          · simp [ha, hi1]
        have hks : koszulExponent p (Finsupp.single a 1) m =
            m.sum fun i e => if i < a ∧ Odd (deg i) then e else 0 := by
          rw [koszulExponent_apply, Finsupp.sum_single_index (by simp)]
          apply Finsupp.sum_congr
          intro i _
          by_cases h1 : i < a ∧ Odd (deg i)
          · simp [h1, ha, (hp i).mp h1.2]
          · have h2 : ¬ (i < a ∧ p a = 1 ∧ p i = 1) := fun hh => h1 ⟨hh.1, (hp i).mpr hh.2.2⟩
            simp [h1, h2]
        have hpow : ((-1 : ℤˣ) ^ oddDegree p m) * ((-1 : ℤˣ) ^ koszulExponent p m (Finsupp.single a 1)) =
            (-1 : ℤˣ) ^ koszulExponent p (Finsupp.single a 1) m := by
          rw [← pow_add]
          have hsum : oddDegree p m + koszulExponent p m (Finsupp.single a 1) =
              koszulExponent p (Finsupp.single a 1) m + 2 * koszulExponent p m (Finsupp.single a 1) := by
            omega
          rw [hsum, pow_add, pow_mul]; simp
        rw [hma]
        simp only [Nat.cast_zero, zero_add, one_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_one]
        rw [smul_smul, hpow, hks]
        rcases Nat.even_or_odd (m.sum fun i e => if i < a ∧ Odd (deg i) then e else 0) with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, pow_mul, pow_mul]; simp
        · rw [hk, pow_succ, pow_succ, pow_mul, pow_mul]; simp [Units.neg_smul]
      · have ha_not : ¬ Odd (deg a) := fun h => ha ((hp a).mp h)
        rw [ite_eq_right ha, ite_eq_right ha_not, hcoeff]
        have hkz : koszulExponent p m (Finsupp.single a 1) = 0 := by
          rw [koszulExponent_apply]
          change ∑ i ∈ m.support, (Finsupp.single a (1 : ℕ)).sum
            (fun η k => if η < i ∧ p i = 1 ∧ p η = 1 then k * m i else 0) = 0
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Finsupp.sum_single_index (by simp)]
          simp [ha]
        rw [hkz, pow_zero, one_smul]
        simp
    · have hrep : ∃ i, Odd (deg i) ∧ 1 < m i + Finsupp.single a 1 i := by
        by_contra h
        apply hsq
        rw [hsq_iff]
        intro i hi
        by_contra hgt
        push Not at hgt
        exact h ⟨i, hi, by simpa [Finsupp.add_apply] using hgt⟩
      rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd deg a m hrep, Int.cast_zero, zero_mul]
      have hx0 : (x.coeff d).coeff (m + Finsupp.single a 1) = 0 :=
        (x.coeff d).coeff_eq_zero_of_not_oddSquarefree hsq
      by_cases ha : p a = 1
      · rw [ite_eq_left ha]; dsimp only [twS]
        rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply,
          SuperMvPowerSeries.coeff_pderiv, hx0, smul_zero, mul_zero, smul_zero]
      · rw [ite_eq_right ha, SuperMvPowerSeries.coeff_pderiv, hx0, smul_zero, mul_zero]
  · intro a x y
    refine NovikovSeries.ext fun d => ?_
    let s := (finite_add_eq_of_energy hpos hfin d).toFinset
    have hs (q : D × D) : q ∈ s ↔ q.1 + q.2 = d := Set.Finite.mem_toFinset _
    let xtw : 𝒮(p, e, A) :=
      if p a = 1 then
        { coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A A) (x.coeff d)
          finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
            ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ }
      else x
    have hxtw_coeff : ∀ d', xtw.coeff d' = if p a = 1 then twS (x.coeff d') else x.coeff d' := by
      intro d'; dsimp only [xtw, twS]; split_ifs <;> rfl
    change dS a ((x * y).coeff d) = (D_L a x * y + xtw * D_L a y).coeff d
    rw [NovikovSeries.coeff_add,
      NovikovSeries.coeff_mul_eq_sum (s := s) (fun q hq => (hs q).mp hq)
        (fun u v huv _ _ => (hs (u, v)).mpr huv),
      NovikovSeries.coeff_mul_eq_sum (s := s) (fun q hq => (hs q).mp hq)
        (fun u v huv _ _ => (hs (u, v)).mpr huv),
      NovikovSeries.coeff_mul_eq_sum (s := s) (fun q hq => (hs q).mp hq)
        (fun u v huv _ _ => (hs (u, v)).mpr huv),
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hdS_mul, hxtw_coeff q.1]
    rfl
  · intro a d c
    refine NovikovSeries.ext fun d' => ?_
    show dS a ((NovikovSeries.single d (SuperMvPowerSeries.C p (AlgHom.id A A) c)).coeff d') = 0
    by_cases hd : d' = d
    · subst hd
      rw [NovikovSeries.coeff_single_same, hdS_apply, SuperMvPowerSeries.pderiv_C]
      split_ifs <;> simp [twS]
    · rw [NovikovSeries.coeff_single_of_ne hd, map_zero]
  · intro a b
    refine NovikovSeries.ext fun d => ?_
    show dS a ((NovikovSeries.single 0 (SuperMvPowerSeries.X p (AlgHom.id A A) b)).coeff d) =
      (if b = a then (1 : 𝒮(p, e, A)) else 0).coeff d
    by_cases hd : d = 0
    · subst hd
      rw [NovikovSeries.coeff_single_same, hdS_apply, SuperMvPowerSeries.pderiv_X]
      by_cases hba : b = a
      · rw [ite_eq_left hba, ite_eq_left hba, NovikovSeries.coeff_one, ite_eq_left rfl]
        split_ifs <;> simp [twS]
      · rw [ite_eq_right hba, ite_eq_right hba, NovikovSeries.coeff_zero]
        split_ifs <;> simp [twS]
    · rw [NovikovSeries.coeff_single_of_ne hd, map_zero]
      by_cases hba : b = a
      · rw [ite_eq_left hba, NovikovSeries.coeff_one, ite_eq_right hd]
      · rw [ite_eq_right hba, NovikovSeries.coeff_zero]

/-- Left partial derivative chain rule and parity preservation for admissible Novikov super
substitution by parity-homogeneous series with vanishing constant term at zero. -/
theorem novikovSuperSubstitution_leftDeriv
    {D K A : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (h2 : ∀ x : A, x + x = 0 → x = 0)
    (V : K → 𝒮(p, e, A))
    (hV : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((V i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (σ : 𝒮(p, e, A) →+* 𝒮(p, e, A))
    (hσ : ∀ f, NovikovSuperSubstitution p e V f (σ f))
    (D_L : K → 𝒮(p, e, A) →ₗ[A] 𝒮(p, e, A))
    (hDL : ∀ (a : K) (x : 𝒮(p, e, A)) (d : D),
      (D_L a x).coeff d =
        if p a = 1 then
          SuperMvPowerSeries.twist p (AlgHom.id A A)
            (SuperMvPowerSeries.pderiv p (AlgHom.id A A) a (x.coeff d))
        else SuperMvPowerSeries.pderiv p (AlgHom.id A A) a (x.coeff d)) :
    (∀ (c : A) (f : 𝒮(p, e, A)), σ (c • f) = c • σ f) ∧
    (∀ (f : 𝒮(p, e, A)) (q : ZMod 2),
      (∀ d m, (f.coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = q) →
      ∀ d m, ((σ f).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = q) ∧
    (∀ (b : K) (f : 𝒮(p, e, A)),
      D_L b (σ f) = ∑ a : K, D_L b (V a) * σ (D_L a f)) := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain ⟨D_L', hDL'_apply, -, hDL'_mul, hDL'_const, hDL'_X⟩ :=
    exists_novikovLeftDeriv (A := A) p e hpos hfin
  have hDL_eq : ∀ a f, D_L a f = D_L' a f := fun a f =>
    NovikovSeries.ext fun d => (hDL a f d).trans (hDL'_apply a f d).symm
  obtain ⟨hs, hq⟩ := novikovSuper_relations_of_parity hpos hfin h2 hpar
  obtain ⟨σ₀, hσ₀, hσ₀_smul, hσ₀_mon, hσ₀_fd⟩ :=
    novikovSuperSubstitution_ringHom hpos hfin V hV hs hq
  have hσ_eq : ∀ f, σ f = σ₀ f := by
    intro f
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
    have h1 := ((NovikovSuperSubstitution_def _ _ _ _ _).mp (hσ f) d n).2
    have h2' := ((NovikovSuperSubstitution_def _ _ _ _ _).mp (hσ₀ f) d n).2
    exact h1.trans h2'.symm
  have hσ_smul : ∀ (c : A) (f : 𝒮(p, e, A)), σ (c • f) = c • σ f := fun c f => by
    rw [hσ_eq, hσ_eq, hσ₀_smul]
  have hσ_mon : ∀ t : D × (K →₀ ℕ),
      σ (NovikovSeries.single t.1 (SuperMvPowerSeries.monomial p (AlgHom.id A A) t.2 1)) =
        NovikovSeries.single t.1 1 *
          (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod := fun t => by
    rw [hσ_eq]; exact hσ₀_mon t
  have hσ_fd : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, A),
      (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((σ f).coeff d).coeff n = ((σ f').coeff d).coeff n := fun d n => by
    obtain ⟨s, h⟩ := hσ₀_fd d n
    exact ⟨s, fun f f' hf => by rw [hσ_eq, hσ_eq]; exact h f f' hf⟩
  have hDL_fd : ∀ (a : K) (d : D) (n : K →₀ ℕ),
      ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, A),
        (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          ((D_L a f).coeff d).coeff n = ((D_L a f').coeff d).coeff n := by
    intro a d n
    refine ⟨{(d, n + Finsupp.single a 1)}, fun f f' hf => ?_⟩
    have hval := hf (d, n + Finsupp.single a 1) (Finset.mem_singleton_self _)
    rw [hDL a f d, hDL a f' d]
    by_cases ha : p a = 1
    · rw [ite_eq_left ha, ite_eq_left ha, SuperMvPowerSeries.coeff_twist,
        SuperMvPowerSeries.coeff_twist, SuperMvPowerSeries.coeff_pderiv,
        SuperMvPowerSeries.coeff_pderiv, hval]
    · rw [ite_eq_right ha, ite_eq_right ha, SuperMvPowerSeries.coeff_pderiv,
        SuperMvPowerSeries.coeff_pderiv, hval]
  -- Parity preservation of `σ`
  have hpar_mon : ∀ (t : D × (K →₀ ℕ)) (d : D) (n : K →₀ ℕ),
      (((NovikovSeries.single t.1 1 *
        (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff n) ≠ 0 →
      (oddDegree p n : ZMod 2) = (oddDegree p t.2 : ZMod 2) := by
    intro t d n hne
    let G : ZMod 2 → AddSubgroup A := fun q =>
      if q = 0 then ⊤ else ⊥
    let degM : D × (K →₀ ℕ) →+ ZMod 2 :=
      { toFun := fun x => (oddDegree p x.2 : ZMod 2)
        map_zero' := by simp [oddDegree_apply]
        map_add' := fun x y => by
          change (oddDegree p (x.2 + y.2) : ZMod 2) = (oddDegree p x.2 : ZMod 2) + (oddDegree p y.2 : ZMod 2)
          rw [oddDegree_apply, oddDegree_apply, oddDegree_apply,
            Finsupp.sum_add_index' (by intro i; simp)
              (by intro i e1 e2; by_cases h : p i = 1 <;> simp [h]),
            Nat.cast_add] }
    have hG : ∀ i j (a b : A), a ∈ G i → b ∈ G j → a * b ∈ G (i + j) := by
      intro i j a b ha hb
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp [G]
        · rw [show G j = ⊥ from ite_eq_right hj] at hb
          rw [AddSubgroup.mem_bot.mp hb, mul_zero]; exact AddSubgroup.zero_mem _
      · rw [show G i = ⊥ from ite_eq_right hi] at ha
        rw [AddSubgroup.mem_bot.mp ha, zero_mul]; exact AddSubgroup.zero_mem _
    have h1 : (1 : A) ∈ G 0 := by simp [G]
    have hVm : ∀ a d' n', ((V a).coeff d').coeff n' ∈ G (degM (0, Finsupp.single a 1) - degM (d', n')) := by
      intro a d' n'
      by_cases h0 : ((V a).coeff d').coeff n' = 0
      · rw [h0]; exact AddSubgroup.zero_mem _
      · have hpa := hpar a d' n' h0
        have hsing : degM (0, Finsupp.single a 1) = p a := by
          change (oddDegree p (Finsupp.single a 1) : ZMod 2) = p a
          rw [oddDegree_apply, Finsupp.sum_single_index (by simp)]
          rcases hz2 (p a) with h | h <;> simp [h]
        have hsub0 : degM (0, Finsupp.single a 1) - degM (d', n') = 0 := by
          rw [hsing]; change p a - (oddDegree p n' : ZMod 2) = 0; rw [hpa, sub_self]
        rw [hsub0]; simp [G]
    have hmem := novikovSuper_homogeneous_monomial hG degM h1 hVm t d n
    by_contra hne2
    have hsub : degM t - degM (d, n) ≠ 0 := by
      intro h0
      exact hne2 (sub_eq_zero.mp h0).symm
    rw [show G (degM t - degM (d, n)) = ⊥ from ite_eq_right hsub] at hmem
    exact hne (AddSubgroup.mem_bot.mp hmem)
  have hσ_par : ∀ (f : 𝒮(p, e, A)) (q : ZMod 2),
      (∀ d m, (f.coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = q) →
      ∀ d m, ((σ f).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = q := by
    intro f q hf d m hne
    let N := (novikovSuper_monomials_finite hpos hfin V hV d m).toFinset
    have hsum := novikovSuperSubstitution_coeff_eq_sum (hσ f) d m N
      (fun t ht => (Set.Finite.mem_toFinset _).mpr ht)
    rw [hsum] at hne
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := left_ne_zero_of_mul ht
    have h2' := right_ne_zero_of_mul ht
    exact (hpar_mon t d m h2').trans (hf t.1 t.2 h1)
  refine ⟨hσ_smul, hσ_par, ?_⟩
  intro b
  -- Build LHS and RHS as `A`-linear maps and apply `novikovSuper_linearMap_ext`.
  let σLin : 𝒮(p, e, A) →ₗ[A] 𝒮(p, e, A) :=
    { toFun := σ
      map_add' := map_add σ
      map_smul' := fun c f => hσ_smul c f }
  let mulL (x : 𝒮(p, e, A)) : 𝒮(p, e, A) →ₗ[A] 𝒮(p, e, A) :=
    { toFun := fun f => x * f
      map_add' := mul_add x
      map_smul' := fun c f => by
        rw [RingHom.id_apply, (novikovSuper_smul_eq_mul c f).2,
          (novikovSuper_smul_eq_mul c (x * f)).2, mul_assoc] }
  let LHS : 𝒮(p, e, A) →ₗ[A] 𝒮(p, e, A) := (D_L b).comp σLin
  let RHS : 𝒮(p, e, A) →ₗ[A] 𝒮(p, e, A) :=
    ∑ a : K, (mulL (D_L b (V a))).comp (σLin.comp (D_L a))
  have hRHS_apply : ∀ f, RHS f = ∑ a : K, D_L b (V a) * σ (D_L a f) := fun f => by
    simp [RHS, mulL, σLin]
  have hLHS_fd : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, A),
      (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((LHS f).coeff d).coeff n = ((LHS f').coeff d).coeff n := by
    intro d n
    obtain ⟨s1, hs1⟩ := hDL_fd b d n
    choose A1 hA1 using hσ_fd
    refine ⟨s1.biUnion (fun t => A1 t.1 t.2), fun f f' hf => ?_⟩
    exact hs1 (σ f) (σ f') fun t ht =>
      hA1 t.1 t.2 f f' fun r hr => hf r (Finset.mem_biUnion.mpr ⟨t, ht, hr⟩)
  have hRHS_fd : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, A),
      (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((RHS f).coeff d).coeff n = ((RHS f').coeff d).coeff n := by
    intro d n
    have hterm : ∀ a : K, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, A),
        (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          (((D_L b (V a) * σ (D_L a f)).coeff d).coeff n) =
          (((D_L b (V a) * σ (D_L a f')).coeff d).coeff n) := by
      intro a
      obtain ⟨s1, hs1⟩ := novikovSuper_mul_finitelyDetermined hpos hfin (D_L b (V a)) d n
      choose A1 hA1 using hσ_fd
      choose A2 hA2 using hDL_fd a
      refine ⟨s1.biUnion (fun t => (A1 t.1 t.2).biUnion fun r => A2 r.1 r.2), fun f f' hf => ?_⟩
      refine (hs1 (σ (D_L a f)) (σ (D_L a f')) fun t ht => ?_).1
      refine hA1 t.1 t.2 (D_L a f) (D_L a f') fun r hr => ?_
      exact hA2 r.1 r.2 f f' fun u hu =>
        hf u (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨r, hr, hu⟩⟩)
    choose Sa hSa using hterm
    refine ⟨Finset.univ.biUnion Sa, fun f f' hf => ?_⟩
    rw [hRHS_apply f, hRHS_apply f']
    rw [NovikovSeries.coeff_sum, superCoeff_sum, NovikovSeries.coeff_sum, superCoeff_sum]
    refine Finset.sum_congr rfl fun a _ =>
      hSa a f f' fun t ht => hf t (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ht⟩)
  -- Parity of `D_L b (V a)` is `p a + p b`
  have hpar_DV : ∀ a d n, (((D_L b (V a)).coeff d).coeff n) ≠ 0 →
      (oddDegree p n : ZMod 2) = p a + p b := by
    intro a d n hne
    rw [hDL b (V a) d] at hne
    have hVne : ((V a).coeff d).coeff (n + Finsupp.single b 1) ≠ 0 := by
      intro h0
      apply hne
      by_cases hb : p b = 1
      · rw [ite_eq_left hb, SuperMvPowerSeries.coeff_twist, AlgHom.id_apply,
          SuperMvPowerSeries.coeff_pderiv, h0, smul_zero, mul_zero, smul_zero]
      · rw [ite_eq_right hb, SuperMvPowerSeries.coeff_pderiv, h0, smul_zero, mul_zero]
    have hp1 := hpar a d (n + Finsupp.single b 1) hVne
    have hadd : (oddDegree p (n + Finsupp.single b 1) : ZMod 2) =
        (oddDegree p n : ZMod 2) + p b := by
      rw [oddDegree_apply, oddDegree_apply,
        Finsupp.sum_add_index' (by intro i; simp)
          (by intro i e1 e2; by_cases h : p i = 1 <;> simp [h]),
        Finsupp.sum_single_index (by simp), Nat.cast_add]
      rcases hz2 (p b) with h | h <;> simp [h]
    rw [hadd] at hp1
    have h2z : ∀ x : ZMod 2, x + x = 0 := by decide
    calc (oddDegree p n : ZMod 2)
        = (oddDegree p n : ZMod 2) + p b + p b := by rw [add_assoc, h2z, add_zero]
      _ = p a + p b := by rw [hp1]
  have htw_V : ∀ j : K,
      ({ coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A A) ((V j).coeff d)
         finite_lt := fun C => ((V j).finite_lt C).subset fun d hd =>
           ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ } : 𝒮(p, e, A)) =
      (if p j = 1 then (-1 : ℤˣ) else 1) • V j := by
    intro j
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
    rw [novikovSuper_coeff_units_smul]
    show (SuperMvPowerSeries.twist p (AlgHom.id A A) ((V j).coeff d)).coeff n = _
    rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply]
    by_cases h0 : ((V j).coeff d).coeff n = 0
    · rw [h0, smul_zero, smul_zero]
    · have hpj := hpar j d n h0
      by_cases hj : p j = 1
      · rw [ite_eq_left hj]
        have hodd : Odd (oddDegree p n) := ZMod.natCast_eq_one_iff_odd.mp (hpj.trans hj)
        rw [hodd.neg_one_pow]
      · rw [ite_eq_right hj]
        have hj0 : p j = 0 := (hz2 (p j)).resolve_right hj
        have heven : Even (oddDegree p n) :=
          Nat.not_odd_iff_even.mp fun ho =>
            zero_ne_one (hj0.symm.trans (hpj.symm.trans (ZMod.natCast_eq_one_iff_odd.mpr ho)))
        rw [heven.neg_one_pow]
  have htw_X : ∀ j : K,
      ({ coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A A)
           ((NovikovSeries.single (0 : D) (SuperMvPowerSeries.X p (AlgHom.id A A) j) : 𝒮(p, e, A)).coeff d)
         finite_lt := fun C => ((NovikovSeries.single (0 : D)
           (SuperMvPowerSeries.X p (AlgHom.id A A) j) : 𝒮(p, e, A)).finite_lt C).subset fun d hd =>
           ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ } : 𝒮(p, e, A)) =
      (if p j = 1 then (-1 : ℤˣ) else 1) •
        NovikovSeries.single (0 : D) (SuperMvPowerSeries.X p (AlgHom.id A A) j) := by
    intro j
    refine NovikovSeries.ext fun d => ?_
    show SuperMvPowerSeries.twist p (AlgHom.id A A)
      ((NovikovSeries.single (0 : D) (SuperMvPowerSeries.X p (AlgHom.id A A) j) : 𝒮(p, e, A)).coeff d) = _
    by_cases hd : d = 0
    · subst hd
      rw [NovikovSeries.coeff_single_same]
      rcases hz2 (p j) with hj | hj
      · rw [ite_eq_right (by rw [hj]; decide), one_smul, NovikovSeries.coeff_single_same,
          SuperMvPowerSeries.twist_X_of_even hj]
      · rw [ite_eq_left hj, Units.neg_smul, one_smul, NovikovSeries.coeff_neg,
          NovikovSeries.coeff_single_same, SuperMvPowerSeries.twist_X_of_odd hj]
    · rw [NovikovSeries.coeff_single_of_ne hd, map_zero]
      by_cases hj : p j = 1
      · rw [ite_eq_left hj, Units.neg_smul, one_smul, NovikovSeries.coeff_neg,
          NovikovSeries.coeff_single_of_ne hd, neg_zero]
      · rw [ite_eq_right hj, one_smul, NovikovSeries.coeff_single_of_ne hd]
  have hXmon_eq : ∀ j : K, SuperMvPowerSeries.X p (AlgHom.id A A) j =
      SuperMvPowerSeries.monomial p (AlgHom.id A A) (Finsupp.single j 1) 1 := by
    intro j
    refine SuperMvPowerSeries.ext (funext fun n => ?_)
    by_cases hn : n = Finsupp.single j 1
    · subst hn
      have hsq : OddSquarefree p (Finsupp.single j 1) := by
        rw [TauCeti.oddSquarefree_iff]
        intro i _
        by_cases h : j = i
        · subst h; simp
        · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
      rw [SuperMvPowerSeries.coeff_X_same, SuperMvPowerSeries.coeff_monomial_same hsq]
    · rw [SuperMvPowerSeries.coeff_X_ne hn, SuperMvPowerSeries.coeff_monomial_ne hn]
  have hC1_eq : (SuperMvPowerSeries.monomial p (AlgHom.id A A) 0 (1 : A)) =
      SuperMvPowerSeries.C p (AlgHom.id A A) 1 := by
    refine SuperMvPowerSeries.ext (funext fun n => ?_)
    rw [SuperMvPowerSeries.coeff_C]
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left rfl, SuperMvPowerSeries.coeff_monomial_same (oddSquarefree_zero p)]
    · rw [ite_eq_right hn, SuperMvPowerSeries.coeff_monomial_ne hn]
  have hσ_X : ∀ j : K,
      σ (NovikovSeries.single (0 : D) (SuperMvPowerSeries.X p (AlgHom.id A A) j)) = V j := by
    intro j
    rw [hXmon_eq j, hσ_mon (0, Finsupp.single j 1)]
    have hsupp : (Finsupp.single j (1 : ℕ)).support = {j} := Finsupp.support_single j one_ne_zero
    rw [hsupp, Finset.sort_singleton]
    simp [NovikovSeries.single_zero_one]
  -- Inductive check on every monomial `e[p, A, (d, m)]`
  have hmon_eq : ∀ (k : ℕ) (d : D) (m : K →₀ ℕ), Finsupp.degree m = k →
      LHS (NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A A) m 1)) =
      RHS (NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A A) m 1)) := by
    intro k
    induction k with
    | zero =>
      intro d m hm
      have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
      subst hm0
      have hσ1 : σ (NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A A) 0 1)) =
          NovikovSeries.single d (SuperMvPowerSeries.C p (AlgHom.id A A) 1) := by
        rw [hσ_mon (d, 0), Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil,
          mul_one]
        exact congrArg (NovikovSeries.single d) (SuperMvPowerSeries.ext (funext fun n => by
          rw [SuperMvPowerSeries.coeff_one, SuperMvPowerSeries.coeff_C]))
      rw [hRHS_apply]
      change D_L b (σ (NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A A) 0 1))) = _
      rw [hσ1, hDL_eq, hDL'_const]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      rw [hC1_eq, hDL_eq a, hDL'_const, map_zero, mul_zero]
    | succ k ih =>
      intro d m hm
      by_cases hsq : OddSquarefree p m
      · have hne : m.support.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
          rw [h, map_zero] at hm; omega
        let j : K := m.support.min' hne
        have hj_mem : j ∈ m.support := Finset.min'_mem m.support hne
        have hj_pos : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj_mem)
        let m' : K →₀ ℕ := m - Finsupp.single j 1
        have hm_eq : Finsupp.single j 1 + m' = m := by
          ext i
          simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h : j = i
          · subst h; rw [ite_eq_left rfl]; omega
          · simp [h]
        have hmin_m' : ∀ i ∈ m'.support, j ≤ i := by
          intro i hi
          refine Finset.min'_le m.support i ?_
          rw [Finsupp.mem_support_iff] at hi ⊢
          intro h0; apply hi; simp [m', h0]
        have hdeg_m' : Finsupp.degree m' = k := by
          have hd := congrArg Finsupp.degree hm_eq
          rw [map_add, Finsupp.degree_single, hm] at hd; omega
        let Xj : 𝒮(p, e, A) := NovikovSeries.single 0 (SuperMvPowerSeries.X p (AlgHom.id A A) j)
        let y : 𝒮(p, e, A) := NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A A) m' 1)
        have hfact : NovikovSeries.single d (SuperMvPowerSeries.monomial p (AlgHom.id A A) m 1) =
            Xj * y := by
          dsimp only [Xj, y]
          have hid : ((AlgHom.id A A) ^ oddDegree p (Finsupp.single j 1)) (1 : A) = 1 := by
            have h1 : (AlgHom.id A A) ^ oddDegree p (Finsupp.single j 1) = AlgHom.id A A := one_pow _
            rw [h1]; rfl
          rw [hXmon_eq j, NovikovSeries.single_mul_single, zero_add,
            SuperMvPowerSeries.monomial_mul_monomial, hid, mul_one, hm_eq]
          have hkz : koszulExponent p (Finsupp.single j 1) m' = 0 := by
            rw [koszulExponent_apply, Finsupp.sum_single_index (by simp)]
            change ∑ i ∈ m'.support, (if i < j ∧ p j = 1 ∧ p i = 1 then m' i * 1 else 0) = 0
            refine Finset.sum_eq_zero fun i hi => ?_
            have hle := hmin_m' i hi
            simp [not_lt.mpr hle]
          rw [hkz, pow_zero, one_smul]
        rw [hfact, hRHS_apply]
        change D_L b (σ (Xj * y)) = ∑ a : K, D_L b (V a) * σ (D_L a (Xj * y))
        rw [map_mul, hσ_X j, hDL_eq b, hDL'_mul b (V j) (σ y), ← hDL_eq b (V j), ← hDL_eq b (σ y)]
        have hLHS_tw : (if p b = 1 then
            ({ coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A A) ((V j).coeff d)
               finite_lt := fun C => ((V j).finite_lt C).subset fun d hd =>
                 ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ } : 𝒮(p, e, A))
            else V j) = (if p b = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • V j := by
          by_cases hb : p b = 1
          · rw [ite_eq_left hb, htw_V j]
            by_cases hj : p j = 1
            · rw [ite_eq_left hj, ite_eq_left ⟨hb, hj⟩]
            · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.2)]
          · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.1), one_smul]
        rw [hLHS_tw]
        have hih : D_L b (σ y) = ∑ a : K, D_L b (V a) * σ (D_L a y) := by
          have h0 := ih d m' hdeg_m'
          rwa [hRHS_apply] at h0
        rw [hih, Finset.mul_sum]
        have hRHS_expand : ∀ a : K, D_L b (V a) * σ (D_L a (Xj * y)) =
            (if j = a then D_L b (V a) * σ y else 0) +
            ((if p b = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • V j) * (D_L b (V a) * σ (D_L a y)) := by
          intro a
          rw [hDL_eq a (Xj * y), hDL'_mul a Xj y, hDL'_X a j, ← hDL_eq a y, map_add, map_mul,
            map_mul, mul_add]
          congr 1
          · by_cases hja : j = a
            · rw [ite_eq_left hja, ite_eq_left hja, map_one, one_mul]
            · rw [ite_eq_right hja, ite_eq_right hja, map_zero, zero_mul, mul_zero]
          · have hXtw : (if p a = 1 then
                ({ coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A A) (Xj.coeff d)
                   finite_lt := fun C => (Xj.finite_lt C).subset fun d hd =>
                     ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ } : 𝒮(p, e, A))
                else Xj) = (if p a = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • Xj := by
              by_cases ha : p a = 1
              · rw [ite_eq_left ha, htw_X j]
                by_cases hj : p j = 1
                · rw [ite_eq_left hj, ite_eq_left ⟨ha, hj⟩]
                · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.2)]
              · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1), one_smul]
            have hu_mulR : ∀ (u : ℤˣ) (x z : 𝒮(p, e, A)), x * (u • z) = u • (x * z) := by
              intro u x z
              rcases Int.units_eq_one_or u with rfl | rfl
              · simp
              · simp only [Units.neg_smul, one_smul]; exact mul_neg x z
            have hu_mulL : ∀ (u : ℤˣ) (x z : 𝒮(p, e, A)), (u • x) * z = u • (x * z) := by
              intro u x z
              rcases Int.units_eq_one_or u with rfl | rfl
              · simp
              · simp only [Units.neg_smul, one_smul]; exact neg_mul x z
            rw [hXtw, map_zsmul_unit, hσ_X j, ← mul_assoc, hu_mulR]
            have hcomm : D_L b (V a) * V j =
                (if p a + p b = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • (V j * D_L b (V a)) :=
              novikovSuper_supercommute hpos hfin (hpar_DV a) (hpar j)
            rw [hcomm, smul_smul, hu_mulL, hu_mulL, mul_assoc]
            congr 2
            have hsign : ∀ pa pb pj : ZMod 2,
                (if pa = 1 ∧ pj = 1 then (-1 : ℤˣ) else 1) *
                (if pa + pb = 1 ∧ pj = 1 then (-1 : ℤˣ) else 1) =
                if pb = 1 ∧ pj = 1 then (-1 : ℤˣ) else 1 := by decide
            rw [hsign (p a) (p b) (p j)]
        simp_rw [hRHS_expand, Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ j,
          Finset.mem_univ, ite_true]
      · have hzero : SuperMvPowerSeries.monomial p (AlgHom.id A A) m (1 : A) = 0 :=
          SuperMvPowerSeries.monomial_eq_zero_of_not_oddSquarefree hsq 1
        rw [hzero, NovikovSeries.single_zero, map_zero, map_zero]
  have hLinEq : LHS = RHS :=
    novikovSuper_linearMap_ext hLHS_fd hRHS_fd fun t => hmon_eq (Finsupp.degree t.2) t.1 t.2 rfl
  intro f
  have h0 := LinearMap.congr_fun hLinEq f
  rwa [hRHS_apply] at h0

/-- Left partial derivative chain rule and parity preservation for loop bulk substitution
`IsLoopBulkSubstitution` on `𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))`. -/
theorem loopBulkSubstitution_leftDeriv
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (σ : 𝒮(p, e, A∞) →+* 𝒮(p, e, A∞))
    (hσ : ∀ f, IsLoopBulkSubstitution p e u f (σ f))
    (D_L : K → 𝒮(p, e, A∞) →ₗ[A∞] 𝒮(p, e, A∞))
    (hDL : ∀ (a : K) (x : 𝒮(p, e, A∞)) (d : D),
      (D_L a x).coeff d =
        if p a = 1 then
          SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
            (SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
        else SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d)) :
    ∃ V : K → 𝒮(p, e, A∞),
      (∀ i d m, ((V i).coeff d).coeff m =
        HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
          (((u i).coeff d).coeff m)) ∧
      (∀ i, ((V i).coeff 0).coeff 0 = 0) ∧
      (∀ i d m, ((V i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i) ∧
      (∀ (c : A∞) (f : 𝒮(p, e, A∞)), σ (c • f) = c • σ f) ∧
      (∀ (f : 𝒮(p, e, A∞)) (q : ZMod 2),
        (∀ d m, (f.coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = q) →
        ∀ d m, ((σ f).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = q) ∧
      (∀ (b : K) (f : 𝒮(p, e, A∞)),
        D_L b (σ f) = ∑ a : K, D_L b (V a) * σ (D_L a f)) := by
  let ι : LaurentSeries ℂ →+* A∞ :=
    HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  obtain ⟨φ, hc, hsingle⟩ := novikovSuper_coeff_map p e ι
  let V : K → 𝒮(p, e, A∞) := fun i => φ (u i)
  have hV_coeff : ∀ i d m, ((V i).coeff d).coeff m = ι (((u i).coeff d).coeff m) :=
    fun i d m => hc (u i) d m
  have hV0 : ∀ i, ((V i).coeff 0).coeff 0 = 0 := fun i => by
    rw [hV_coeff, hu i, map_zero]
  have hVpar : ∀ i d m, ((V i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i := by
    intro i d m hne
    rw [hV_coeff] at hne
    exact hpar i d m fun h0 => hne (by rw [h0, map_zero])
  have h2A : ∀ x : A∞, x + x = 0 → x = 0 := by
    intro x hx
    refine HahnSeries.ext (funext fun k => ?_)
    apply LaurentPolynomial.ext; intro z
    have h := congrArg (fun y : A∞ => (y.coeff k).coeff z) hx
    rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    exact add_self_eq_zero.mp h
  have hσ_sub : ∀ f, NovikovSuperSubstitution p e V f (σ f) := by
    intro f
    have hrow := (loopBulkSubstitution_iff_rowSum p e hpos hfin u hu f (σ f)).mp (hσ f)
    have hw (t : D × (K →₀ ℕ)) (d : D) (m : K →₀ ℕ) :
        ((NovikovSeries.single t.1 1 *
          (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m =
        ι (((NovikovSeries.single t.1 1 *
          (List.map (fun i => u i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m) := by
      rw [← hc, map_mul, hsingle, map_list_prod, List.map_map]
      simp only [Function.comp_def, map_pow, V]
    rw [NovikovSuperSubstitution_def]
    intro d m
    have hfin_m := novikovSuper_monomials_finite hpos hfin V hV0 d m
    refine ⟨hfin_m.subset fun t ht h0 => ht (by show _ * _ = _; rw [h0, mul_zero]), ?_⟩
    rw [hrow d m]
    let N := (novikovSuper_monomials_finite hpos hfin u hu d m).toFinset
    have hsub : Function.support (fun t : D × (K →₀ ℕ) => (f.coeff t.1).coeff t.2 *
        ((NovikovSeries.single t.1 1 *
          (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m) ⊆ N := by
      intro t ht
      rw [Function.mem_support] at ht
      refine (Set.Finite.mem_toFinset _).mpr fun h0 => ht ?_
      rw [hw t d m, h0, map_zero, mul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hw t d m, mul_comm]
  obtain ⟨hsmul, hspar, hchain⟩ :=
    novikovSuperSubstitution_leftDeriv p e hpos hfin h2A V hV0 hVpar σ hσ_sub D_L hDL
  exact ⟨V, hV_coeff, hV0, hVpar, hsmul, hspar, hchain⟩

/-- Matrix Leibniz rule, inverse parity preservation, conjugation to cancel the right factor `Aθ`,
and chain rule under loop bulk substitution for the `z`-weighted left bulk derivative. -/
theorem matrixLeftDeriv_conjugate_chain
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (σ : 𝒮(p, e, A∞) →+* 𝒮(p, e, A∞))
    (hσ : ∀ f, IsLoopBulkSubstitution p e u f (σ f))
    (D_L : K → 𝒮(p, e, A∞) →ₗ[A∞] 𝒮(p, e, A∞))
    (hDL : ∀ (a : K) (x : 𝒮(p, e, A∞)) (d : D),
      (D_L a x).coeff d =
        if p a = 1 then
          SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
            (SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
        else SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
    (Aθ Φθ ΨW : Matrix K K (𝒮(p, e, A∞)))
    (hAθ_unit : IsUnit Aθ)
    (hAθ_hom : ∀ i j d m, (((Aθ i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j)
    (hΦθ_hom : ∀ i j d m, (((Φθ i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j)
    (hΨW : ∀ i j, IsLoopBulkSubstitution p e u ((Φθ * Ring.inverse Aθ) i j) (ΨW i j))
    (MY_slice MXZ_slice C_mat : K → Matrix K K (𝒮(p, e, A∞))) :
    let zS : A∞ := HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1)
    let D_mat (a : K) (M : Matrix K K (𝒮(p, e, A∞))) : Matrix K K (𝒮(p, e, A∞)) :=
      fun i j => (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (M i j))
    (∀ a, D_mat a Aθ + MY_slice a * Aθ = Aθ * C_mat a) →
    (∀ a, D_mat a Φθ + MXZ_slice a * Φθ = Φθ * C_mat a) →
    ∃ V : K → 𝒮(p, e, A∞),
      (∀ i d m, ((V i).coeff d).coeff m =
        HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
          (((u i).coeff d).coeff m)) ∧
      (∀ i j d m, (((ΨW i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j) ∧
      let J_mat (b a : K) : Matrix K K (𝒮(p, e, A∞)) :=
        Matrix.diagonal fun i =>
          (if p b + p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • D_L b (V a)
      ∀ b, D_mat b ΨW + (∑ a : K, J_mat b a * (MXZ_slice a).map σ) * ΨW =
        ΨW * (∑ a : K, J_mat b a * (MY_slice a).map σ) := by
  intro zS D_mat hEqA hEqΦ
  obtain ⟨D_L', hDL'_apply, -, hDL'_mul, -, -⟩ :=
    exists_novikovLeftDeriv (A := A∞) p e hpos hfin
  have hDL_eq : ∀ a f, D_L a f = D_L' a f := fun a f =>
    NovikovSeries.ext fun d => (hDL a f d).trans (hDL'_apply a f d).symm
  obtain ⟨V, hV_coeff, -, hVpar, hσ_smul, hσ_par, hσ_chain⟩ :=
    loopBulkSubstitution_leftDeriv p e hpos hfin u hu hpar σ hσ D_L hDL
  -- Entrywise ring endomorphism `twMat` whose fixed points are the parity-homogeneous matrices.
  let twN (x : 𝒮(p, e, A∞)) : 𝒮(p, e, A∞) :=
    { coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (x.coeff d)
      finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
        ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ }
  have htwN_coeff : ∀ x d m, ((twN x).coeff d).coeff m =
      ((-1 : ℤˣ) ^ oddDegree p m) • ((x.coeff d).coeff m) := by
    intro x d m
    show (SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (x.coeff d)).coeff m = _
    rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply]
  have htwN_mul : ∀ x y, twN (x * y) = twN x * twN y := by
    intro x y
    refine NovikovSeries.ext fun d => ?_
    let s := (finite_add_eq_of_energy hpos hfin d).toFinset
    have hs (q : D × D) : q ∈ s ↔ q.1 + q.2 = d := Set.Finite.mem_toFinset _
    change SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((x * y).coeff d) =
      (twN x * twN y).coeff d
    rw [NovikovSeries.coeff_mul_eq_sum (s := s) (fun q hq => (hs q).mp hq)
        (fun u v huv _ _ => (hs (u, v)).mpr huv),
      NovikovSeries.coeff_mul_eq_sum (s := s) (fun q hq => (hs q).mp hq)
        (fun u v huv _ _ => (hs (u, v)).mpr huv),
      map_sum]
    exact Finset.sum_congr rfl fun q _ => map_mul _ _ _
  have htwN_add : ∀ x y, twN (x + y) = twN x + twN y := fun x y =>
    NovikovSeries.ext fun d => map_add _ _ _
  have htwN_zero : twN 0 = 0 := NovikovSeries.ext fun d => map_zero _
  have htwN_one : twN 1 = 1 := NovikovSeries.ext fun d => by
    show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((1 : 𝒮(p, e, A∞)).coeff d) = _
    by_cases hd : d = 0
    · subst hd; rw [NovikovSeries.coeff_one, ite_eq_left rfl, map_one]
    · rw [NovikovSeries.coeff_one, ite_eq_right hd, map_zero]
  let sgnZ (q : ZMod 2) : ℤˣ := if q = 1 then (-1 : ℤˣ) else 1
  have hsgnZ_add : ∀ q1 q2 : ZMod 2, sgnZ (q1 + q2) = sgnZ q1 * sgnZ q2 := by
    intro q1 q2; fin_cases q1 <;> fin_cases q2 <;> decide
  have hsgnZ_self : ∀ q : ZMod 2, sgnZ (q + q) = 1 := by
    intro q; fin_cases q <;> decide
  have hsgnZ_sq : ∀ q : ZMod 2, sgnZ q * sgnZ q = 1 := by
    intro q; fin_cases q <;> decide
  have hu_zero : ∀ u : ℤˣ, u • (0 : 𝒮(p, e, A∞)) = 0 := by
    intro u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hu_add : ∀ (u : ℤˣ) (x y : 𝒮(p, e, A∞)), u • (x + y) = u • x + u • y := by
    intro u x y; rcases Int.units_eq_one_or u with rfl | rfl <;> simp [add_comm]
  have hu_sum : ∀ (u : ℤˣ) (s : Finset K) (f : K → 𝒮(p, e, A∞)),
      u • (∑ k ∈ s, f k) = ∑ k ∈ s, u • f k := by
    intro u s f; rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Finset.sum_neg_distrib]
  have hu_mulL : ∀ (u : ℤˣ) (x y : 𝒮(p, e, A∞)), (u • x) * y = u • (x * y) := by
    intro u x y
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp only [Units.neg_smul, one_smul]; exact neg_mul x y
  have hu_mulR : ∀ (u : ℤˣ) (x y : 𝒮(p, e, A∞)), x * (u • y) = u • (x * y) := by
    intro u x y
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp only [Units.neg_smul, one_smul]; exact mul_neg x y
  have hsgnZ_tri : ∀ a b c : ZMod 2, sgnZ (a + b) = sgnZ (a + c) * sgnZ (c + b) := by decide
  have hsgnZ_ne : ∀ a b : ZMod 2, b ≠ a → sgnZ a * sgnZ b = -1 := by decide
  let twMat : Matrix K K (𝒮(p, e, A∞)) →+* Matrix K K (𝒮(p, e, A∞)) :=
    { toFun := fun M i j => sgnZ (p i + p j) • twN (M i j)
      map_zero' := Matrix.ext fun i j => by
        show sgnZ (p i + p j) • twN 0 = 0; rw [htwN_zero, hu_zero]
      map_one' := Matrix.ext fun i j => by
        show sgnZ (p i + p j) • twN ((1 : Matrix K K (𝒮(p, e, A∞))) i j) =
          (1 : Matrix K K (𝒮(p, e, A∞))) i j
        rw [Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl, hsgnZ_self, one_smul, htwN_one]
        · rw [ite_eq_right hij, htwN_zero, hu_zero]
      map_add' := fun M1 M2 => Matrix.ext fun i j => by
        show sgnZ (p i + p j) • twN (M1 i j + M2 i j) =
          sgnZ (p i + p j) • twN (M1 i j) + sgnZ (p i + p j) • twN (M2 i j)
        rw [htwN_add, hu_add]
      map_mul' := fun M1 M2 => Matrix.ext fun i j => by
        show sgnZ (p i + p j) • twN (∑ k : K, M1 i k * M2 k j) =
          ∑ k : K, (sgnZ (p i + p k) • twN (M1 i k)) * (sgnZ (p k + p j) • twN (M2 k j))
        have hsum : twN (∑ k : K, M1 i k * M2 k j) = ∑ k : K, twN (M1 i k * M2 k j) := by
          refine NovikovSeries.ext fun d => ?_
          show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((∑ k : K, M1 i k * M2 k j).coeff d) = _
          rw [NovikovSeries.coeff_sum, NovikovSeries.coeff_sum, map_sum]
        rw [hsum, hu_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [htwN_mul, hu_mulL, hu_mulR, smul_smul, hsgnZ_tri (p i) (p j) (p k)] }
  have hodd_iff : ∀ n : ℕ, (-1 : ℤˣ) ^ n = sgnZ (n : ZMod 2) := fun n => by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hz : (n : ZMod 2) = 0 := by
        rw [hk, ← two_mul, Nat.cast_mul]; simp [show (2 : ZMod 2) = 0 by decide]
      rw [hz, show sgnZ 0 = 1 by decide, Even.neg_one_pow ⟨k, hk⟩]
    · have hz : (n : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr ⟨k, hk⟩
      rw [hz, show sgnZ 1 = -1 by decide, Odd.neg_one_pow ⟨k, hk⟩]
  have htw_iff : ∀ M : Matrix K K (𝒮(p, e, A∞)),
      twMat M = M ↔ ∀ i j d m, (((M i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j := by
    intro M
    constructor
    · intro hM i j d m hne
      have he := congrArg (fun X : Matrix K K (𝒮(p, e, A∞)) => ((X i j).coeff d).coeff m) hM
      change ((sgnZ (p i + p j) • twN (M i j)).coeff d).coeff m = ((M i j).coeff d).coeff m at he
      rw [novikovSuper_coeff_units_smul, htwN_coeff, smul_smul] at he
      by_contra hne2
      have hu : sgnZ (p i + p j) * (-1 : ℤˣ) ^ oddDegree p m = -1 := by
        rw [hodd_iff]; exact hsgnZ_ne (p i + p j) (oddDegree p m : ZMod 2) hne2
      rw [hu, Units.neg_smul, one_smul] at he
      have h2x : ((M i j).coeff d).coeff m + ((M i j).coeff d).coeff m = 0 := by
        nth_rewrite 1 [← he]; exact neg_add_cancel _
      apply hne
      refine HahnSeries.ext (funext fun k => ?_)
      apply LaurentPolynomial.ext; intro z
      have hz := congrArg (fun y : A∞ => (y.coeff k).coeff z) h2x
      rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hz
      exact add_self_eq_zero.mp hz
    · intro hM
      refine Matrix.ext fun i j => NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
      show ((sgnZ (p i + p j) • twN (M i j)).coeff d).coeff m = ((M i j).coeff d).coeff m
      rw [novikovSuper_coeff_units_smul, htwN_coeff, smul_smul]
      by_cases h0 : ((M i j).coeff d).coeff m = 0
      · rw [h0, smul_zero]
      · have hp := hM i j d m h0
        rw [hodd_iff, hp, hsgnZ_sq, one_smul]
  -- `Ring.inverse Aθ`, `Ψ₀ = Φθ * Ring.inverse Aθ`, and `ΨW` are parity-homogeneous.
  have htwA : twMat Aθ = Aθ := (htw_iff Aθ).mpr hAθ_hom
  have htwAinv : twMat (Ring.inverse Aθ) = Ring.inverse Aθ := by
    have hmul : twMat (Ring.inverse Aθ) * Aθ = 1 := by
      calc twMat (Ring.inverse Aθ) * Aθ
          = twMat (Ring.inverse Aθ) * twMat Aθ := by rw [htwA]
        _ = twMat (Ring.inverse Aθ * Aθ) := (map_mul twMat _ _).symm
        _ = 1 := by rw [Ring.inverse_mul_cancel Aθ hAθ_unit, map_one]
    calc twMat (Ring.inverse Aθ)
        = twMat (Ring.inverse Aθ) * (Aθ * Ring.inverse Aθ) := by
            rw [Ring.mul_inverse_cancel Aθ hAθ_unit, mul_one]
      _ = (twMat (Ring.inverse Aθ) * Aθ) * Ring.inverse Aθ := by rw [mul_assoc]
      _ = Ring.inverse Aθ := by rw [hmul, one_mul]
  let Ψ₀ : Matrix K K (𝒮(p, e, A∞)) := Φθ * Ring.inverse Aθ
  have hΨ₀_hom : ∀ i j d m, (((Ψ₀ i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j :=
    (htw_iff Ψ₀).mp (by dsimp only [Ψ₀]; rw [map_mul, (htw_iff Φθ).mpr hΦθ_hom, htwAinv])
  have hΨW_eq : ΨW = Ψ₀.map σ := by
    refine Matrix.ext fun i j => ?_
    exact IsLoopBulkSubstitution_unique_output p e u (Ψ₀ i j) (ΨW i j) (σ (Ψ₀ i j))
      (hΨW i j) (hσ (Ψ₀ i j))
  have hΨW_hom : ∀ i j d m, (((ΨW i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j := by
    intro i j d m hne
    rw [hΨW_eq, Matrix.map_apply] at hne
    exact hσ_par (Ψ₀ i j) (p i + p j) (hΨ₀_hom i j) d m hne
  -- Matrix Leibniz rule for `D_mat` when left factor is parity-homogeneous.
  have hD_leibniz : ∀ (a : K) (M₁ M₂ : Matrix K K (𝒮(p, e, A∞))),
      (∀ i j d m, (((M₁ i j).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i + p j) →
      D_mat a (M₁ * M₂) = D_mat a M₁ * M₂ + M₁ * D_mat a M₂ := by
    intro a M₁ M₂ hM₁
    have htwM1 : ∀ i k, twN (M₁ i k) = sgnZ (p i + p k) • M₁ i k := by
      intro i k
      have h := congrFun (congrFun ((htw_iff M₁).mpr hM₁) i) k
      change sgnZ (p i + p k) • twN (M₁ i k) = M₁ i k at h
      calc twN (M₁ i k) = (sgnZ (p i + p k) * sgnZ (p i + p k)) • twN (M₁ i k) := by
            rw [hsgnZ_sq, one_smul]
        _ = sgnZ (p i + p k) • (sgnZ (p i + p k) • twN (M₁ i k)) := by rw [mul_smul]
        _ = sgnZ (p i + p k) • M₁ i k := by rw [h]
    refine Matrix.ext fun i j => ?_
    change (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (∑ k : K, M₁ i k * M₂ k j)) =
      (∑ k : K, ((if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (M₁ i k))) * M₂ k j) +
      (∑ k : K, M₁ i k * ((if p a = 1 ∧ p k = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (M₂ k j))))
    rw [map_sum, Finset.smul_sum, hu_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDL_eq a (M₁ i k * M₂ k j), hDL'_mul a (M₁ i k) (M₂ k j), ← hDL_eq a (M₁ i k),
      ← hDL_eq a (M₂ k j), smul_add, hu_add]
    congr 1
    · rw [hu_mulL, (novikovSuper_smul_eq_mul zS _).1, (novikovSuper_smul_eq_mul zS _).1,
        mul_assoc]
    · have htw_k : (if p a = 1 then twN (M₁ i k) else M₁ i k) =
          (if p a = 1 ∧ p i + p k = 1 then (-1 : ℤˣ) else 1) • M₁ i k := by
        by_cases ha : p a = 1
        · rw [ite_eq_left ha, htwM1 i k]
          dsimp only [sgnZ]
          by_cases hik : p i + p k = 1
          · rw [ite_eq_left hik, ite_eq_left ⟨ha, hik⟩]
          · rw [ite_eq_right hik, ite_eq_right (fun h => hik h.2)]
        · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1), one_smul]
      change (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) •
        (zS • ((if p a = 1 then twN (M₁ i k) else M₁ i k) * D_L a (M₂ k j))) = _
      rw [htw_k, (novikovSuper_smul_eq_mul zS _).2, (novikovSuper_smul_eq_mul zS _).2,
        hu_mulL, hu_mulR, hu_mulL, smul_smul, mul_assoc]
      congr 1
      have hsign : ∀ pa pi pk : ZMod 2,
          (if pa = 1 ∧ pi = 1 then (-1 : ℤˣ) else 1) *
          (if pa = 1 ∧ pi + pk = 1 then (-1 : ℤˣ) else 1) =
          if pa = 1 ∧ pk = 1 then (-1 : ℤˣ) else 1 := by decide
      rw [hsign (p a) (p i) (p k)]
  -- Cancel `Aθ` on the right to get the differential equation for `Ψ₀`.
  have hEqΨ₀ : ∀ a : K, D_mat a Ψ₀ + MXZ_slice a * Ψ₀ = Ψ₀ * MY_slice a := by
    intro a
    have hΦeq : Ψ₀ * Aθ = Φθ := by
      dsimp only [Ψ₀]; rw [mul_assoc, Ring.inverse_mul_cancel Aθ hAθ_unit, mul_one]
    have h1 : D_mat a Ψ₀ * Aθ + Ψ₀ * D_mat a Aθ + MXZ_slice a * (Ψ₀ * Aθ) = (Ψ₀ * Aθ) * C_mat a := by
      rw [← hD_leibniz a Ψ₀ Aθ hΨ₀_hom, hΦeq]; exact hEqΦ a
    have h2 : (D_mat a Ψ₀ + MXZ_slice a * Ψ₀) * Aθ = (Ψ₀ * MY_slice a) * Aθ := by
      have hA := hEqA a
      have hΨA : Ψ₀ * D_mat a Aθ + Ψ₀ * (MY_slice a * Aθ) = Ψ₀ * (Aθ * C_mat a) := by
        rw [← mul_add, hA]
      rw [add_mul, mul_assoc (MXZ_slice a) Ψ₀ Aθ]
      have hsub : D_mat a Ψ₀ * Aθ + MXZ_slice a * (Ψ₀ * Aθ) =
          Ψ₀ * (Aθ * C_mat a) - Ψ₀ * D_mat a Aθ := by
        rw [← mul_assoc Ψ₀ Aθ (C_mat a), ← h1]; abel
      rw [hsub, ← hΨA, mul_assoc Ψ₀ (MY_slice a) Aθ]; abel
    calc D_mat a Ψ₀ + MXZ_slice a * Ψ₀
        = ((D_mat a Ψ₀ + MXZ_slice a * Ψ₀) * Aθ) * Ring.inverse Aθ := by
            rw [mul_assoc, Ring.mul_inverse_cancel Aθ hAθ_unit, mul_one]
      _ = ((Ψ₀ * MY_slice a) * Aθ) * Ring.inverse Aθ := by rw [h2]
      _ = Ψ₀ * MY_slice a := by rw [mul_assoc, Ring.mul_inverse_cancel Aθ hAθ_unit, mul_one]
  -- Chain rule and Jacobian commutation for `ΨW = Ψ₀.map σ`.
  refine ⟨V, hV_coeff, hΨW_hom, ?_⟩
  intro J_mat b
  have hσ_mat_mul : ∀ M₁ M₂ : Matrix K K (𝒮(p, e, A∞)),
      (M₁ * M₂).map σ = M₁.map σ * M₂.map σ := fun M₁ M₂ =>
    Matrix.ext fun i j => by
      rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => map_mul σ _ _
  have hσ_mat_add : ∀ M₁ M₂ : Matrix K K (𝒮(p, e, A∞)),
      (M₁ + M₂).map σ = M₁.map σ + M₂.map σ := fun M₁ M₂ =>
    Matrix.ext fun i j => map_add σ _ _
  have hD_chain : D_mat b ΨW = ∑ a : K, J_mat b a * (D_mat a Ψ₀).map σ := by
    refine Matrix.ext fun i j => ?_
    rw [hΨW_eq]
    change (if p b = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • D_L b (σ (Ψ₀ i j))) =
      (∑ a : K, J_mat b a * (D_mat a Ψ₀).map σ) i j
    rw [hσ_chain b (Ψ₀ i j), Finset.smul_sum, hu_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [J_mat]
    rw [Matrix.diagonal_mul, Matrix.map_apply]
    change (if p b = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • (D_L b (V a) * σ (D_L a (Ψ₀ i j)))) =
      ((if p b + p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • D_L b (V a)) *
        σ ((if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (Ψ₀ i j)))
    rw [map_zsmul_unit, hσ_smul, hu_mulL, hu_mulR, smul_smul,
      (novikovSuper_smul_eq_mul zS _).2, (novikovSuper_smul_eq_mul zS _).2, mul_assoc]
    congr 1
    have hsign : ∀ pa pb pi : ZMod 2,
        (if pb = 1 ∧ pi = 1 then (-1 : ℤˣ) else 1) =
        (if pb + pa = 1 ∧ pi = 1 then (-1 : ℤˣ) else 1) *
          (if pa = 1 ∧ pi = 1 then (-1 : ℤˣ) else 1) := by decide
    rw [hsign (p a) (p b) (p i)]
  -- Parity of `D_L b (V a)` is `p a + p b`, so `J_mat b a` commutes past `ΨW`.
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hpar_DV : ∀ a d m, (((D_L b (V a)).coeff d).coeff m) ≠ 0 →
      (oddDegree p m : ZMod 2) = p a + p b := by
    intro a d m hne
    rw [hDL b (V a) d] at hne
    have hVne : ((V a).coeff d).coeff (m + Finsupp.single b 1) ≠ 0 := by
      intro h0
      apply hne
      by_cases hb : p b = 1
      · rw [ite_eq_left hb, SuperMvPowerSeries.coeff_twist, AlgHom.id_apply,
          SuperMvPowerSeries.coeff_pderiv, h0, smul_zero, mul_zero, smul_zero]
      · rw [ite_eq_right hb, SuperMvPowerSeries.coeff_pderiv, h0, smul_zero, mul_zero]
    have hp1 := hVpar a d (m + Finsupp.single b 1) hVne
    have hadd : (oddDegree p (m + Finsupp.single b 1) : ZMod 2) =
        (oddDegree p m : ZMod 2) + p b := by
      rw [oddDegree_apply, oddDegree_apply,
        Finsupp.sum_add_index' (by intro i; simp)
          (by intro i e1 e2; by_cases h : p i = 1 <;> simp [h]),
        Finsupp.sum_single_index (by simp), Nat.cast_add]
      rcases hz2 (p b) with h | h <;> simp [h]
    rw [hadd] at hp1
    have h2z : ∀ x : ZMod 2, x + x = 0 := by decide
    calc (oddDegree p m : ZMod 2)
        = (oddDegree p m : ZMod 2) + p b + p b := by rw [add_assoc, h2z, add_zero]
      _ = p a + p b := by rw [hp1]
  have hJ_comm : ∀ a : K, J_mat b a * ΨW = ΨW * J_mat b a := by
    intro a
    refine Matrix.ext fun i j => ?_
    dsimp only [J_mat]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hu_mulL, hu_mulR]
    have hcomm : D_L b (V a) * ΨW i j =
        (if p a + p b = 1 ∧ p i + p j = 1 then (-1 : ℤˣ) else 1) • (ΨW i j * D_L b (V a)) :=
      novikovSuper_supercommute hpos hfin (hpar_DV a) (hΨW_hom i j)
    rw [hcomm, smul_smul]
    congr 1
    have hsign : ∀ pa pb pi pj : ZMod 2,
        (if pb + pa = 1 ∧ pi = 1 then (-1 : ℤˣ) else 1) *
        (if pa + pb = 1 ∧ pi + pj = 1 then (-1 : ℤˣ) else 1) =
        if pb + pa = 1 ∧ pj = 1 then (-1 : ℤˣ) else 1 := by decide
    rw [hsign (p a) (p b) (p i) (p j)]
  -- Assemble!
  rw [hD_chain, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmap := congrArg (fun M => M.map σ) (hEqΨ₀ a)
  rw [hσ_mat_add, hσ_mat_mul (MXZ_slice a) Ψ₀, hσ_mat_mul Ψ₀ (MY_slice a), ← hΨW_eq] at hmap
  calc J_mat b a * (D_mat a Ψ₀).map σ + J_mat b a * (MXZ_slice a).map σ * ΨW
      = J_mat b a * ((D_mat a Ψ₀).map σ + (MXZ_slice a).map σ * ΨW) := by
          rw [mul_add, mul_assoc]
    _ = J_mat b a * (ΨW * (MY_slice a).map σ) := by rw [hmap]
    _ = (J_mat b a * ΨW) * (MY_slice a).map σ := by rw [mul_assoc]
    _ = (ΨW * J_mat b a) * (MY_slice a).map σ := by rw [hJ_comm a]
    _ = ΨW * (J_mat b a * (MY_slice a).map σ) := by rw [mul_assoc]

end HodgeAtoms
