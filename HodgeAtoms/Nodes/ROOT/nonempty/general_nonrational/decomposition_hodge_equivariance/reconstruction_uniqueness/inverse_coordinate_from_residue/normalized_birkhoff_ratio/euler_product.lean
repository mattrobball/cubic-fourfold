module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.connection_unique

public noncomputable section
namespace HodgeAtoms

open TauCeti

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The product of an Euler solution with an intertwiner of the Euler directions, normalized by the
value of the intertwiner at the origin, is an Euler solution for the source of the intertwiner. -/
theorem eulerEquation_normalized_product
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (P₀ T Θ H H' C C' : Matrix K K (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let euler (d : D) (m : K →₀ ℕ) : ℂ := (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
    IsUnit P₀ →
    (∀ i j d m k z, (d ≠ 0 ∨ m ≠ 0) → coef (P₀ i j) d m k z = 0) →
    H * P₀ = P₀ * H' →
    (∀ i j d m k z, euler d m * coef (T i j) d m k z =
      coef ((T * (H + C) - H * T) i j) d m k (z + 1)) →
    (∀ i j d m k z, euler d m * coef (Θ i j) d m k z =
      coef ((Θ * (H' + C') - (H + C) * Θ) i j) d m k (z + 1)) →
    ∀ i j d m k z, euler d m * coef ((Ring.inverse P₀ * T * Θ) i j) d m k z =
      coef ((Ring.inverse P₀ * T * Θ * (H' + C') - H' * (Ring.inverse P₀ * T * Θ)) i j)
        d m k (z + 1) := by
  intro R coef euler hPunit hP0 hHP hT hΘ
  classical
  let A := LaurentSeries (LaurentPolynomial ℂ)
  let constA : ℂ → A := fun c => HahnSeries.C (LaurentPolynomial.C c)
  have hconstA_add : ∀ a b : ℂ, constA (a + b) = constA a + constA b := by
    intro a b
    simp [constA, map_add]
  have hconstA_zero : constA 0 = 0 := by
    simp [constA]
  have hconstA_mul : ∀ (c : ℂ) (f : A) (k : ℤ),
      (constA c * f).coeff k = LaurentPolynomial.C c * f.coeff k := by
    intro c f k
    change ((HahnSeries.C (LaurentPolynomial.C c)) * f).coeff k = _
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
  have hconstA_coeff : ∀ (c : ℂ) (f : A) (k z : ℤ),
      (((constA c * f).coeff k).coeff z) = c * ((f.coeff k).coeff z) := by
    intro c f k z
    rw [hconstA_mul c f k, LaurentPolynomial.coeff_C_mul]
  let W : R → R := fun a =>
    { coeff := fun d =>
        { coeff := fun m => constA (euler d m) * (a.coeff d).coeff m
          coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
            rw [(a.coeff d).coeff_eq_zero_of_not_oddSquarefree hm, mul_zero] }
      finite_lt := fun C => (a.finite_lt C).subset fun d hd => by
        refine ⟨?_, hd.2⟩
        intro h0
        apply hd.1
        apply SuperMvPowerSeries.ext
        funext m
        change constA (euler d m) * (a.coeff d).coeff m = 0
        rw [h0]
        simp }
  have hW_coef : ∀ (a : R) (d : D) (m : K →₀ ℕ) (k z : ℤ),
      coef (W a) d m k z = euler d m * coef a d m k z := by
    intro a d m k z
    change ((((constA (euler d m) * (a.coeff d).coeff m).coeff k).coeff z)) = _
    rw [hconstA_coeff]
  have hR_ext : ∀ {a b : R},
      (∀ d m k z, coef a d m k z = coef b d m k z) → a = b := by
    intro a b hab
    apply NovikovSeries.ext
    intro d
    apply SuperMvPowerSeries.ext
    funext m
    apply HahnSeries.ext
    funext k
    apply LaurentPolynomial.ext
    intro z
    exact hab d m k z
  have hW_zero_coeff : ∀ (a : R) (d : D), a.coeff d = 0 → (W a).coeff d = 0 := by
    intro a d hd
    apply SuperMvPowerSeries.ext
    funext m
    change constA (euler d m) * (a.coeff d).coeff m = 0
    rw [hd, SuperMvPowerSeries.coeff_zero, mul_zero]
  have hW_add : ∀ a b : R, W (a + b) = W a + W b := by
    intro a b
    apply NovikovSeries.ext
    intro d
    apply SuperMvPowerSeries.ext
    funext m
    change constA (euler d m) * ((a + b).coeff d).coeff m
      = ((W a + W b).coeff d).coeff m
    rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
      NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, mul_add]
  have hW_mul : ∀ a b : R, W (a * b) = W a * b + a * W b := by
    intro x y
    have hcoe_sum : ∀ (m : K →₀ ℕ) (t : Finset (D × D))
        (f : D × D → SuperMvPowerSeries p (AlgHom.id A A)),
        (∑ q ∈ t, f q).coeff m = ∑ q ∈ t, (f q).coeff m := by
      intro m t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            SuperMvPowerSeries.coeff_add, ih]
    have hprod_formula : ∀ (u v : R) (d : D) (Sfin : Finset (D × D))
        (hSprop : ∀ q ∈ Sfin, q.1 + q.2 = d)
        (hSmem : ∀ u' v', u' + v' = d → u.coeff u' ≠ 0 → v.coeff v' ≠ 0 →
          (u', v') ∈ Sfin)
        (m : K →₀ ℕ), OddSquarefree p m →
        ((u * v).coeff d).coeff m =
          ∑ q ∈ Sfin, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
            ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
              (((u.coeff q.1).coeff r.1) * ((v.coeff q.2).coeff r.2)) := by
      intro u v d Sfin hSprop hSmem m hm
      rw [NovikovSeries.coeff_mul_eq_sum (s := Sfin) hSprop hSmem]
      rw [hcoe_sum m Sfin (fun q => u.coeff q.1 * v.coeff q.2)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [SuperMvPowerSeries.coeff_mul _ _ hm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show (AlgHom.id A A) ^ oddDegree p r.1 = AlgHom.id A A from one_pow _,
        AlgHom.id_apply]
    apply NovikovSeries.ext
    intro d
    apply SuperMvPowerSeries.ext
    funext m
    by_cases hm : OddSquarefree p m
    · let Sfin := (NovikovSeries.finite_setOf_add_eq x y d).toFinset
      have hSprop : ∀ q ∈ Sfin, q.1 + q.2 = d := by
        intro q hq
        exact ((Set.Finite.mem_toFinset _).mp hq).1
      have hSmemXY : ∀ u' v', u' + v' = d → x.coeff u' ≠ 0 → y.coeff v' ≠ 0 →
          (u', v') ∈ Sfin := by
        intro u' v' huv hu hv
        exact (Set.Finite.mem_toFinset _).mpr ⟨huv, hu, hv⟩
      have hSmemWX : ∀ u' v', u' + v' = d → (W x).coeff u' ≠ 0 → y.coeff v' ≠ 0 →
          (u', v') ∈ Sfin := by
        intro u' v' huv hu hv
        refine hSmemXY u' v' huv ?_ hv
        intro h0
        exact hu (hW_zero_coeff x u' h0)
      have hSmemXW : ∀ u' v', u' + v' = d → x.coeff u' ≠ 0 → (W y).coeff v' ≠ 0 →
          (u', v') ∈ Sfin := by
        intro u' v' huv hu hv
        refine hSmemXY u' v' huv hu ?_
        intro h0
        exact hv (hW_zero_coeff y v' h0)
      have hWL : ((W (x * y)).coeff d).coeff m =
          constA (euler d m) * ((x * y).coeff d).coeff m := rfl
      rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, hWL]
      rw [hprod_formula x y d Sfin hSprop hSmemXY m hm,
        hprod_formula (W x) y d Sfin hSprop hSmemWX m hm,
        hprod_formula x (W y) d Sfin hSprop hSmemXW m hm]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hqd : q.1 + q.2 = d := hSprop q hq
      have hrm : r.1 + r.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
      set c := constA (euler d m)
      set c1 := constA (euler q.1 r.1)
      set c2 := constA (euler q.2 r.2)
      set u := (-1 : ℤˣ) ^ koszulExponent p r.1 r.2
      set X := (x.coeff q.1).coeff r.1
      set Y := (y.coeff q.2).coeff r.2
      have hdeuler : euler d m = euler q.1 r.1 + euler q.2 r.2 := by
        rw [← hqd, ← hrm]
        simp only [euler, map_add, Nat.cast_add, Complex.ofReal_add]
        ring
      have hcw : c = c1 + c2 := by
        change constA (euler d m) = constA (euler q.1 r.1) + constA (euler q.2 r.2)
        rw [hdeuler, hconstA_add]
      change c * (u • (X * Y)) = u • ((c1 * X) * Y) + u • (X * (c2 * Y))
      rw [hcw, add_mul, mul_smul_comm, mul_smul_comm]
      have h1 : (c1 * X) * Y = c1 * (X * Y) := mul_assoc c1 X Y
      have h2 : X * (c2 * Y) = c2 * (X * Y) := by
        rw [mul_left_comm X c2 Y]
      rw [h1, h2]
    · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm,
        SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm]
  let zi : R := NovikovSeries.single 0
    (SuperMvPowerSeries.C p (AlgHom.id A A)
      (HahnSeries.C (LaurentPolynomial.T (-1))))
  have hzi_mul_coef : ∀ (a : R) (d : D) (m : K →₀ ℕ) (k z : ℤ),
      coef (zi * a) d m k z = coef a d m k (z + 1) := by
    intro a d m k z
    change ((((NovikovSeries.single 0
      (SuperMvPowerSeries.C p (AlgHom.id A A)
        (HahnSeries.C (LaurentPolynomial.T (-1)))) * a).coeff d).coeff m).coeff k).coeff z = _
    rw [NovikovSeries.coeff_single_zero_mul, SuperMvPowerSeries.coeff_C_mul]
    change (((HahnSeries.C (LaurentPolynomial.T (-1)) * (a.coeff d).coeff m).coeff k).coeff z) = _
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
      LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T]
    rw [show z - (-1) = z + 1 by ring]
  have hC_central : ∀ (c : A) (x : SuperMvPowerSeries p (AlgHom.id A A)),
      x * SuperMvPowerSeries.C p (AlgHom.id A A) c
        = SuperMvPowerSeries.C p (AlgHom.id A A) c * x := by
    intro c x
    apply SuperMvPowerSeries.ext
    funext m
    rw [SuperMvPowerSeries.coeff_mul_C, SuperMvPowerSeries.coeff_C_mul]
    have hσ : (AlgHom.id A A) ^ oddDegree p m = AlgHom.id A A := one_pow _
    rw [hσ, AlgHom.id_apply, mul_comm]
  have hzi_comm : ∀ a : R, zi * a = a * zi := by
    intro a
    apply NovikovSeries.ext
    intro d
    change NovikovSeries.coeff (NovikovSeries.single 0
      (SuperMvPowerSeries.C p (AlgHom.id A A)
        (HahnSeries.C (LaurentPolynomial.T (-1)))) * a) d =
      NovikovSeries.coeff (a * NovikovSeries.single 0
        (SuperMvPowerSeries.C p (AlgHom.id A A)
          (HahnSeries.C (LaurentPolynomial.T (-1))))) d
    rw [NovikovSeries.coeff_single_zero_mul, NovikovSeries.coeff_mul_single_zero]
    exact (hC_central (HahnSeries.C (LaurentPolynomial.T (-1))) (a.coeff d)).symm
  have hP0_zero_A : ∀ i j d m, (d ≠ 0 ∨ m ≠ 0) →
      ((P₀ i j).coeff d).coeff m = 0 := by
    intro i j d m hdm
    apply HahnSeries.ext
    funext k
    apply LaurentPolynomial.ext
    intro z
    change coef (P₀ i j) d m k z = ((0 : A).coeff k).coeff z
    rw [hP0 i j d m k z hdm]
    simp
  have hWP0 : ∀ i j, W (P₀ i j) = 0 := by
    intro i j
    apply NovikovSeries.ext
    intro d
    apply SuperMvPowerSeries.ext
    funext m
    change constA (euler d m) * ((P₀ i j).coeff d).coeff m = 0
    by_cases hdm : d ≠ 0 ∨ m ≠ 0
    · rw [hP0_zero_A i j d m hdm, mul_zero]
    · have hd : d = 0 := Classical.byContradiction fun hd => hdm (Or.inl hd)
      have hm : m = 0 := Classical.byContradiction fun hm => hdm (Or.inr hm)
      rw [hd, hm]
      have he : euler 0 0 = 0 := by simp [euler]
      rw [he, hconstA_zero, zero_mul]
  have hWT : T.map W = zi • (T * (H + C) - H * T) := by
    apply Matrix.ext
    intro i j
    apply hR_ext
    intro d m k z
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hW_coef, hzi_mul_coef]
    exact hT i j d m k z
  have hWΘ : Θ.map W = zi • (Θ * (H' + C') - (H + C) * Θ) := by
    apply Matrix.ext
    intro i j
    apply hR_ext
    intro d m k z
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hW_coef, hzi_mul_coef]
    exact hΘ i j d m k z
  have abstract : ∀ {B : Type} [Ring B] (W' : B → B) (z : B)
      (P T Θ H H' C C' : Matrix K K B),
      (∀ a b : B, W' (a + b) = W' a + W' b) →
      (∀ a b : B, W' (a * b) = W' a * b + a * W' b) →
      (∀ a : B, z * a = a * z) →
      IsUnit P →
      (∀ i j, W' (P i j) = 0) →
      H * P = P * H' →
      T.map W' = z • (T * (H + C) - H * T) →
      Θ.map W' = z • (Θ * (H' + C') - (H + C) * Θ) →
      (Ring.inverse P * T * Θ).map W' =
        z • (Ring.inverse P * T * Θ * (H' + C') - H' * (Ring.inverse P * T * Θ)) := by
    intro B _ W' z P T Θ H H' C C' hWadd' hWmul' hz hPunit hWP hHP hWT hWΘ
    let V : Matrix K K B := Ring.inverse P
    have hWzero : W' 0 = 0 := by
      have h := hWadd' 0 0
      rw [zero_add] at h
      have h' : W' 0 + 0 = W' 0 + W' 0 := by simpa using h
      exact (add_left_cancel h').symm
    have hWone : W' 1 = 0 := by
      have h := hWmul' 1 1
      simp only [one_mul, mul_one] at h
      have h' : W' 1 + 0 = W' 1 + W' 1 := by simpa using h
      exact (add_left_cancel h').symm
    let W'hom : B →+ B :=
      { toFun := W', map_zero' := hWzero, map_add' := hWadd' }
    have hmap_mul : ∀ (M N : Matrix K K B),
        (M * N).map W' = M * N.map W' + M.map W' * N := by
      intro M N
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply]
      rw [show W' (∑ k : K, M i k * N k j) =
          ∑ k : K, W' (M i k * N k j) from
        map_sum W'hom (fun k : K => M i k * N k j) Finset.univ]
      simp_rw [hWmul']
      rw [Finset.sum_add_distrib, add_comm]
    have hmap_one : (1 : Matrix K K B).map W' = 0 := by
      apply Matrix.ext
      intro i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.map_apply, hWone]
      · simp [Matrix.map_apply, hij, hWzero]
    have hWPmap : P.map W' = 0 := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hWP i j
    have hVmap : V.map W' = 0 := by
      have h1 : (V * P).map W' = 0 := by
        rw [Ring.inverse_mul_cancel P hPunit, hmap_one]
      have h2 : (V * P).map W' = V.map W' * P := by
        rw [hmap_mul, hWPmap]
        simp
      have h3 : V.map W' * P = 0 := by
        rw [← h2]
        exact h1
      have h4 : (V.map W' * P) * V = 0 := by
        rw [h3, Matrix.zero_mul]
      rw [Matrix.mul_assoc, Ring.mul_inverse_cancel P hPunit, Matrix.mul_one] at h4
      exact h4
    have hH'V : V * H = H' * V := by
      calc V * H = (V * H) * 1 := (Matrix.mul_one _).symm
        _ = (V * H) * (P * V) := by rw [Ring.mul_inverse_cancel P hPunit]
        _ = V * (H * P) * V := by simp only [Matrix.mul_assoc]
        _ = V * (P * H') * V := by rw [hHP]
        _ = (V * P) * H' * V := by simp only [Matrix.mul_assoc]
        _ = (1 : Matrix K K B) * H' * V := by rw [Ring.inverse_mul_cancel P hPunit]
        _ = H' * V := by rw [Matrix.one_mul]
    have hsmul_mul_left : ∀ (M N : Matrix K K B),
        (z • M) * N = z • (M * N) := fun M N => Matrix.smul_mul z M N
    have hsmul_mul_right : ∀ (M N : Matrix K K B),
        M * (z • N) = z • (M * N) := by
      intro M N
      apply Matrix.ext
      intro i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, (hz (M i k)).symm, mul_assoc]
    have hVTmap : (V * T).map W' = V * T.map W' := by
      rw [hmap_mul, hVmap]
      simp
    change (V * T * Θ).map W' =
      z • (V * T * Θ * (H' + C') - H' * (V * T * Θ))
    have hAB : (V * T) * (Θ * (H' + C') - (H + C) * Θ)
        + (V * (T * (H + C) - H * T)) * Θ
        = V * T * Θ * (H' + C') - H' * (V * T * Θ) := by
      calc (V * T) * (Θ * (H' + C') - (H + C) * Θ)
          + (V * (T * (H + C) - H * T)) * Θ
          = (V * T * Θ * (H' + C') - V * T * (H + C) * Θ)
              + (V * T * (H + C) * Θ - V * H * T * Θ) := by noncomm_ring
        _ = V * T * Θ * (H' + C') - (V * H) * T * Θ := by noncomm_ring
        _ = V * T * Θ * (H' + C') - H' * (V * T * Θ) := by
              rw [hH'V]
              noncomm_ring
    calc (V * T * Θ).map W'
        = ((V * T) * Θ).map W' := rfl
      _ = (V * T) * Θ.map W' + (V * T).map W' * Θ := hmap_mul (V * T) Θ
      _ = (V * T) * (z • (Θ * (H' + C') - (H + C) * Θ))
            + (V * T.map W') * Θ := by rw [hWΘ, hVTmap]
      _ = (V * T) * (z • (Θ * (H' + C') - (H + C) * Θ))
            + (V * (z • (T * (H + C) - H * T))) * Θ := by rw [hWT]
      _ = z • ((V * T) * (Θ * (H' + C') - (H + C) * Θ))
            + (z • (V * (T * (H + C) - H * T))) * Θ := by
              rw [hsmul_mul_right (V * T) (Θ * (H' + C') - (H + C) * Θ),
                hsmul_mul_right V (T * (H + C) - H * T)]
      _ = z • ((V * T) * (Θ * (H' + C') - (H + C) * Θ))
            + z • ((V * (T * (H + C) - H * T)) * Θ) := by
              rw [hsmul_mul_left (V * (T * (H + C) - H * T)) Θ]
      _ = z • (((V * T) * (Θ * (H' + C') - (H + C) * Θ))
            + (V * (T * (H + C) - H * T)) * Θ) := by
              rw [← smul_add]
      _ = z • (V * T * Θ * (H' + C') - H' * (V * T * Θ)) := by
              rw [hAB]
  have hmain := abstract (B := R) (W' := W) (z := zi) (P := P₀) (T := T) (Θ := Θ)
    (H := H) (H' := H') (C := C) (C' := C')
    hW_add hW_mul hzi_comm hPunit hWP0 hHP hWT hWΘ
  intro i j d m k z
  have h := congrArg (fun M : Matrix K K R => coef (M i j) d m k z) hmain
  rw [Matrix.map_apply, hW_coef] at h
  rw [Matrix.smul_apply, smul_eq_mul, hzi_mul_coef] at h
  exact h

end HodgeAtoms
