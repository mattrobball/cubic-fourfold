module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.NovikovSeries.Functoriality
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- For a parity-preserving constant matrix `U` over `ℂ`, substitution of the linear change of
bulk variables `X_i ↦ ∑ j, U i j X_j` on the scalar loop ring promotes to a ring endomorphism of
the loop Laurent-polynomial Novikov ring, whose coefficients at each loop exponent are the
corresponding scalar substitution. It fixes series supported only at degree and bulk variable
zero. -/
theorem linearLoopBulkSubstitution
    {K D : Type} [Fintype K] [DecidableEq K] [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (U : Matrix K K ℂ)
    (hUpar : ∀ i j, U i j ≠ 0 → p i = p j) :
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let V : K → S₀ := fun i => ∑ j, loopConstS p e (U i j) *
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j)
    ∃ (σR : R →+* R) (σS : S₀ →+* S₀),
      (∀ f, NovikovSuperSubstitution p e V f (σS f)) ∧
      (∀ f, IsLoopBulkSubstitution p e V f (σR f)) ∧
      (∀ (z : ℤ) (f : R), σS (loopCoeffHom p e z f) = loopCoeffHom p e z (σR f)) ∧
      (∀ a : R, (∀ d m k (z : ℤ), (d ≠ 0 ∨ m ≠ 0) →
        (((a.coeff d).coeff m).coeff k).coeff z = 0) → σR a = a) := by
  classical
  intro S₀ R V
  let Lc := LaurentSeries ℂ
  let L := LaurentSeries (LaurentPolynomial ℂ)
  let ιL : Lc →+* L := HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  let Acoef : K → K → Lc := fun i j => HahnSeries.C (U i j)
  let Xv : K → TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc) := fun j =>
    TauCeti.SuperMvPowerSeries.X p (AlgHom.id Lc Lc) j
  let W : K → TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc) := fun i =>
    ∑ j : K, TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i j) * Xv j
  have hV_eq : ∀ i, V i = TauCeti.NovikovSeries.single 0 (W i) := by
    intro i
    let sHom : TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc) →+ S₀ :=
      { toFun := TauCeti.NovikovSeries.single 0
        map_zero' := TauCeti.NovikovSeries.single_zero 0
        map_add' := TauCeti.NovikovSeries.single_add 0 }
    change V i = sHom (W i)
    simp only [V, W, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show loopConstS p e (U i j) * TauCeti.NovikovSeries.single 0 (Xv j) =
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i j) * Xv j)
    rw [loopConstS_apply, TauCeti.NovikovSeries.single_mul_single, zero_add]
  have hW0 : ∀ i, (W i).coeff 0 = 0 := by
    intro i
    change (∑ j : K, TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i j) * Xv j).coeff 0 = 0
    rw [HodgeAtoms.superCoeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [TauCeti.SuperMvPowerSeries.coeff_C_mul]
    have hne : (0 : K →₀ ℕ) ≠ Finsupp.single j 1 := by
      intro h
      have := congrArg (fun m : K →₀ ℕ => m j) h
      simp at this
    rw [TauCeti.SuperMvPowerSeries.coeff_X_ne hne, mul_zero]
  have hV0 : ∀ i, ((V i).coeff 0).coeff 0 = 0 := by
    intro i
    rw [hV_eq i, TauCeti.NovikovSeries.coeff_single_same]
    exact hW0 i
  have hC_comm_X : ∀ (c : Lc) (j : K),
      TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c * Xv j =
        Xv j * TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c := by
    intro c j
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (p j) with hj | hj
    · have h := TauCeti.SuperMvPowerSeries.commute_X_C_of_even (par := p)
        (σ := AlgHom.id Lc Lc) hj c
      exact h.symm
    · have h := TauCeti.SuperMvPowerSeries.X_mul_C_of_odd (par := p)
        (σ := AlgHom.id Lc Lc) hj c
      simpa [Xv] using h.symm
  have hmul_smul_unit : ∀ (c : Lc) (u : ℤˣ)
      (y : TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc)),
      TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c * (u • y) =
        u • (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c * y) := by
    intro c u y
    rcases Int.units_eq_one_or u with hu | hu
    · subst hu; simp
    · subst hu; simp
  have hprod : ∀ (c₁ c₂ : Lc) (a b : K),
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₁ * Xv a) *
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₂ * Xv b) =
      TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (c₁ * c₂) * (Xv a * Xv b) := by
    intro c₁ c₂ a b
    calc
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₁ * Xv a) *
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₂ * Xv b)
          = TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₁ *
              (Xv a * (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₂ * Xv b)) := by
                rw [mul_assoc]
      _ = TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₁ *
              ((Xv a * TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₂) * Xv b) := by
                rw [mul_assoc]
      _ = TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₁ *
              ((TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₂ * Xv a) * Xv b) := by
                rw [← hC_comm_X c₂ a]
      _ = TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₁ *
              (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₂ * (Xv a * Xv b)) := by
                rw [mul_assoc]
      _ = (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₁ *
              TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) c₂) * (Xv a * Xv b) := by
                rw [← mul_assoc]
      _ = TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (c₁ * c₂) * (Xv a * Xv b) := by
                rw [map_mul]
  have hW_super : ∀ i j, W i * W j =
      ((-1 : ℤˣ) ^ (p i * p j)) • (W j * W i) := by
    intro i j
    let u : ℤˣ := (-1 : ℤˣ) ^ (p i * p j)
    change W i * W j = u • (W j * W i)
    have hexp : W i * W j =
        ∑ x : K, ∑ y : K,
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x) * Xv x) *
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y) * Xv y) := by
      simp only [W]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    have hexp' : W j * W i =
        ∑ y : K, ∑ x : K,
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y) * Xv y) *
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x) * Xv x) := by
      simp only [W]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    have hterm : ∀ x y : K,
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x) * Xv x) *
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y) * Xv y) =
        u • ((TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y) * Xv y) *
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x) * Xv x)) := by
      intro x y
      by_cases hz : U i x = 0 ∨ U j y = 0
      · rcases hz with hx | hy
        · have h1 : Acoef i x = 0 := by simp [Acoef, hx]
          simp [h1]
        · have h2 : Acoef j y = 0 := by simp [Acoef, hy]
          simp [h2]
      · push_neg at hz
        obtain ⟨hx, hy⟩ := hz
        have hpx : p x = p i := (hUpar i x hx).symm
        have hpy : p y = p j := (hUpar j y hy).symm
        calc
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x) * Xv x) *
              (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y) * Xv y)
              = TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x * Acoef j y) *
                  (Xv x * Xv y) := hprod _ _ _ _
          _ = TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x * Acoef j y) *
                (((-1 : ℤˣ) ^ (p x * p y)) • (Xv y * Xv x)) := by
                rw [TauCeti.SuperMvPowerSeries.X_mul_X]
          _ = ((-1 : ℤˣ) ^ (p x * p y)) •
                (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x * Acoef j y) *
                  (Xv y * Xv x)) := hmul_smul_unit _ _ _
          _ = u • (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y * Acoef i x) *
                  (Xv y * Xv x)) := by
                rw [hpx, hpy, mul_comm (Acoef i x) (Acoef j y)]
          _ = u • ((TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y) * Xv y) *
                  (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x) * Xv x)) := by
                rw [hprod]
    have hsum_scalar : ∀ (f : K → K → TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc)),
        (∑ x : K, ∑ y : K, u • f x y) = u • (∑ x : K, ∑ y : K, f x y) := by
      intro f
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.smul_sum]
    calc
      W i * W j
          = ∑ x : K, ∑ y : K,
              (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x) * Xv x) *
              (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y) * Xv y) :=
              hexp
      _ = ∑ x : K, ∑ y : K, u •
              ((TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y) * Xv y) *
              (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x) * Xv x)) := by
              exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
      _ = u • (∑ x : K, ∑ y : K,
              (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y) * Xv y) *
              (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x) * Xv x)) :=
              hsum_scalar _
      _ = u • (∑ y : K, ∑ x : K,
              (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef j y) * Xv y) *
              (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Lc Lc) (Acoef i x) * Xv x)) := by
              congr 1
              exact Finset.sum_comm
      _ = u • (W j * W i) := by rw [hexp']
  have hsign : ∀ x y : ZMod 2,
      ((-1 : ℤˣ) ^ (x * y)) = if x = 1 ∧ y = 1 then (-1 : ℤˣ) else 1 := by
    intro x y
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 x with hx | hx <;> rcases h01 y with hy | hy <;> simp [hx, hy]
  let sHom : TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc) →+ S₀ :=
    { toFun := TauCeti.NovikovSeries.single 0
      map_zero' := TauCeti.NovikovSeries.single_zero 0
      map_add' := TauCeti.NovikovSeries.single_add 0 }
  have hsS : ∀ a b, V a * V b =
      (if p a = 1 ∧ p b = 1 then (-1 : ℤˣ) else 1) • (V b * V a) := by
    intro a b
    rw [hV_eq a, hV_eq b]
    have h1 : (TauCeti.NovikovSeries.single (0 : D) (W a) : S₀) *
        (TauCeti.NovikovSeries.single (0 : D) (W b) : S₀) =
        (TauCeti.NovikovSeries.single (0 : D) (W a * W b) : S₀) := by
      rw [TauCeti.NovikovSeries.single_mul_single, zero_add]
    have h2 : (TauCeti.NovikovSeries.single (0 : D) (W b) : S₀) *
        (TauCeti.NovikovSeries.single (0 : D) (W a) : S₀) =
        (TauCeti.NovikovSeries.single (0 : D) (W b * W a) : S₀) := by
      rw [TauCeti.NovikovSeries.single_mul_single, zero_add]
    rw [h1, h2, hW_super a b]
    change sHom (((-1 : ℤˣ) ^ (p a * p b)) • (W b * W a)) =
      (if p a = 1 ∧ p b = 1 then (-1 : ℤˣ) else 1) • sHom (W b * W a)
    rw [map_zsmul_unit sHom, hsign (p a) (p b)]
  have hsS' : ∀ a b, V a * V b =
      (if p a = 1 ∧ p b = 1 then (-1 : ℤˣ) else 1) • (V b * V a) := hsS
  have hchar : ∀ x : S₀, x = -x → x = 0 := by
    intro x hx
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply HahnSeries.ext
    funext k
    have hk0 := congrArg (fun z : S₀ => ((z.coeff d).coeff m).coeff k) hx
    have hk : (((x.coeff d).coeff m).coeff k) = -(((x.coeff d).coeff m).coeff k) := by
      rw [TauCeti.NovikovSeries.coeff_neg, TauCeti.SuperMvPowerSeries.coeff_neg,
        HahnSeries.coeff_neg] at hk0
      exact hk0
    have h2 : (2 : ℂ) * (((x.coeff d).coeff m).coeff k) = 0 := by
      have hsum : (((x.coeff d).coeff m).coeff k) + (((x.coeff d).coeff m).coeff k) = 0 := by
        have h' := congrArg (fun z : ℂ => z + (((x.coeff d).coeff m).coeff k)) hk
        exact h'.trans (neg_add_cancel _)
      simpa [two_mul] using hsum
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hqS : ∀ a, p a = 1 → V a * V a = 0 := by
    intro a ha
    have h := hsS a a
    rw [show (if (p a = 1 ∧ p a = 1) then (-1 : ℤˣ) else 1) = (-1 : ℤˣ) from by simp [ha]] at h
    have hneg : V a * V a = -(V a * V a) := by
      simpa using h
    exact hchar (V a * V a) hneg
  let superFun : TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc) →
      TauCeti.SuperMvPowerSeries p (AlgHom.id L L) := fun s =>
    ⟨fun n => ιL (s.coeff n), fun hn => by
      rw [s.coeff_eq_zero_of_not_oddSquarefree hn, map_zero]⟩
  let superMap : TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc) →+*
      TauCeti.SuperMvPowerSeries p (AlgHom.id L L) :=
    { toFun := superFun
      map_one' := by
        apply TauCeti.SuperMvPowerSeries.ext
        funext n
        change ιL ((1 : TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc)).coeff n) =
          (1 : TauCeti.SuperMvPowerSeries p (AlgHom.id L L)).coeff n
        rw [TauCeti.SuperMvPowerSeries.coeff_one, TauCeti.SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp
      map_zero' := by
        apply TauCeti.SuperMvPowerSeries.ext
        funext n
        change ιL ((0 : TauCeti.SuperMvPowerSeries p (AlgHom.id Lc Lc)).coeff n) = 0
        rw [TauCeti.SuperMvPowerSeries.coeff_zero, map_zero]
      map_add' := fun x y => by
        apply TauCeti.SuperMvPowerSeries.ext
        funext n
        change ιL ((x + y).coeff n) = ιL (x.coeff n) + ιL (y.coeff n)
        rw [TauCeti.SuperMvPowerSeries.coeff_add, map_add]
      map_mul' := fun x y => by
        apply TauCeti.SuperMvPowerSeries.ext
        funext n
        change ιL ((x * y).coeff n) =
          ((superFun x) * (superFun y)).coeff n
        by_cases hn : OddSquarefree p n
        · rw [HodgeAtoms.superCoeff_mul x y hn,
            HodgeAtoms.superCoeff_mul (superFun x) (superFun y) hn, map_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          change ιL (((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) •
              (x.coeff q.1 * y.coeff q.2)) =
            ((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) •
              (ιL (x.coeff q.1) * ιL (y.coeff q.2))
          rw [map_zsmul_unit, map_mul]
        · rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn,
            map_zero, TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn] }
  let ζ : S₀ →+* R :=
    TauCeti.NovikovSeries.mapRingHom superMap (AddMonoidHom.id D)
      TauCeti.NovikovSeries.exists_period_rescale_id
  let VR : K → R := fun i => ζ (V i)
  have hVR_coeff (i : K) : (VR i).coeff 0 = superMap ((V i).coeff 0) := by
    show (ζ (V i)).coeff 0 = _
    rw [show ζ = TauCeti.NovikovSeries.mapRingHom superMap (AddMonoidHom.id D)
      TauCeti.NovikovSeries.exists_period_rescale_id from rfl,
      TauCeti.NovikovSeries.mapRingHom_apply,
      TauCeti.NovikovSeries.coeff_map_id_right]
    rfl
  have hV0R : ∀ i, ((VR i).coeff 0).coeff 0 = 0 := by
    intro i
    rw [hVR_coeff i]
    change ιL (((V i).coeff 0).coeff 0) = 0
    rw [hV0 i, map_zero]
  have hsR : ∀ a b, VR a * VR b =
      (if p a = 1 ∧ p b = 1 then (-1 : ℤˣ) else 1) • (VR b * VR a) := by
    intro a b
    show ζ (V a) * ζ (V b) = _
    rw [← map_mul, hsS a b, map_zsmul_unit, map_mul]
  have hqR : ∀ a, p a = 1 → VR a * VR a = 0 := by
    intro a ha
    show ζ (V a) * ζ (V a) = 0
    rw [← map_mul, hqS a ha, map_zero]
  obtain ⟨σS, hσS_sub, _, _, _⟩ :=
    HodgeAtoms.novikovSuperSubstitution_ringHom (par := p) (energy := e) (L := Lc)
      hp hfin V hV0 hsS hqS
  obtain ⟨σR, hσR_sub, _, _, _⟩ :=
    HodgeAtoms.novikovSuperSubstitution_ringHom (par := p) (energy := e) (L := L)
      hp hfin VR hV0R hsR hqR
  -- Slicing Laurent series in the loop variable.
  let sliceL (z : ℤ) : L →+ Lc :=
    { toFun := fun v =>
        { coeff := fun k => (v.coeff k).coeff z
          isPWO_support' := v.isPWO_support'.mono fun k hk h0 => hk (by dsimp only; simp [h0]) }
      map_zero' := by
        apply HahnSeries.ext; funext k
        change ((0 : L).coeff k).coeff z = 0
        rw [HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero]; simp
      map_add' := fun x y => by
        apply HahnSeries.ext; funext k
        change (((x + y).coeff k).coeff z) = (x.coeff k).coeff z + (y.coeff k).coeff z
        rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
  have hsliceL_coeff : ∀ (z : ℤ) (v : L) (k : ℤ),
      (sliceL z v).coeff k = (v.coeff k).coeff z := fun _ _ _ => rfl
  have hsliceL_supp : ∀ (z : ℤ) (v : L), (sliceL z v).support ⊆ v.support := by
    intro z v k hk h0
    exact hk (by rw [hsliceL_coeff]; simp [h0])
  have hlp_sum : ∀ (s : Finset (ℤ × ℤ)) (g : ℤ × ℤ → LaurentPolynomial ℂ) (z : ℤ),
      (∑ i ∈ s, g i).coeff z = ∑ i ∈ s, (g i).coeff z := by
    intro s g z
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  have hslice_mul : ∀ (z : ℤ) (l : Lc) (v : L),
      sliceL z (ιL l * v) = l * sliceL z v := by
    intro z l v
    apply HahnSeries.ext
    funext k
    rw [hsliceL_coeff]
    have hιsupp : (ιL l).support ⊆ l.support := by
      rw [HahnSeries.mapRingHom_apply]
      exact HahnSeries.support_map_subset l
        (ZeroHomClass.toZeroHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ))
    rw [HahnSeries.coeff_mul_left' l.isPWO_support hιsupp,
      HahnSeries.coeff_mul_right' v.isPWO_support (hsliceL_supp z v),
      hlp_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [HahnSeries.coeff_mapRingHom, LaurentPolynomial.coeff_C_mul, hsliceL_coeff]
  have hslice_eq : ∀ (z : ℤ) (a : R) (d : D) (m : K →₀ ℕ),
      ((loopCoeffHom p e z a).coeff d).coeff m =
        sliceL z (((a.coeff d).coeff m)) := by
    intro z a d m
    apply HahnSeries.ext
    funext k
    rw [loopCoeffHom_coeff]
    rfl
  have hmon_lift : ∀ (t : D × (K →₀ ℕ)),
      TauCeti.NovikovSeries.single t.1 1 *
        (List.map (fun i => VR i ^ t.2 i) (t.2.support.sort)).prod =
      ζ (TauCeti.NovikovSeries.single t.1 1 *
        (List.map (fun i => V i ^ t.2 i) (t.2.support.sort)).prod) := by
    intro t
    rw [map_mul]
    congr 1
    · show TauCeti.NovikovSeries.single t.1 1 =
        ζ (TauCeti.NovikovSeries.single t.1 1)
      rw [show ζ = TauCeti.NovikovSeries.mapRingHom superMap (AddMonoidHom.id D)
        TauCeti.NovikovSeries.exists_period_rescale_id from rfl,
        TauCeti.NovikovSeries.mapRingHom_apply, TauCeti.NovikovSeries.map_single]
      change TauCeti.NovikovSeries.single t.1
        (1 : TauCeti.SuperMvPowerSeries p (AlgHom.id L L)) =
        TauCeti.NovikovSeries.single t.1 (superMap 1)
      rw [map_one superMap]
    · rw [map_list_prod, List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro i _
      show VR i ^ t.2 i = ζ (V i ^ t.2 i)
      rw [map_pow]
  have hmon_coeff : ∀ (t : D × (K →₀ ℕ)) (d : D) (m : K →₀ ℕ),
      (((TauCeti.NovikovSeries.single t.1 1 *
        (List.map (fun i => VR i ^ t.2 i) (t.2.support.sort)).prod).coeff d).coeff m) =
      ιL ((((TauCeti.NovikovSeries.single t.1 1 *
        (List.map (fun i => V i ^ t.2 i) (t.2.support.sort)).prod).coeff d).coeff m)) := by
    intro t d m
    rw [hmon_lift t]
    change ((ζ (TauCeti.NovikovSeries.single t.1 1 *
      (List.map (fun i => V i ^ t.2 i) (t.2.support.sort)).prod)).coeff d).coeff m = _
    rw [show ζ = TauCeti.NovikovSeries.mapRingHom superMap (AddMonoidHom.id D)
        TauCeti.NovikovSeries.exists_period_rescale_id from rfl,
      TauCeti.NovikovSeries.mapRingHom_apply,
      TauCeti.NovikovSeries.coeff_map_id_right]
    rfl
  have hslice : ∀ (z : ℤ) (f : R),
      σS (loopCoeffHom p e z f) = loopCoeffHom p e z (σR f) := by
    intro z f
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    let s := (HodgeAtoms.novikovSuper_monomials_finite (par := p) (energy := e)
      hp hfin V hV0 d m).toFinset
    have hs_mem : ∀ t, ((TauCeti.NovikovSeries.single t.1 1 *
        (List.map (fun i => V i ^ t.2 i) (t.2.support.sort)).prod).coeff d).coeff m ≠ 0 →
        t ∈ s := fun t ht => (Set.Finite.mem_toFinset _).mpr ht
    have hL := HodgeAtoms.novikovSuperSubstitution_coeff_eq_sum
      (hσS_sub (loopCoeffHom p e z f)) d m s hs_mem
    have hs_memR : ∀ t, ((TauCeti.NovikovSeries.single t.1 1 *
        (List.map (fun i => VR i ^ t.2 i) (t.2.support.sort)).prod).coeff d).coeff m ≠ 0 →
        t ∈ s := by
      intro t ht
      apply hs_mem t
      intro hzero
      apply ht
      rw [hmon_coeff t d m, hzero, map_zero]
    have hR := HodgeAtoms.novikovSuperSubstitution_coeff_eq_sum
      (hσR_sub f) d m s hs_memR
    rw [hL, hslice_eq z (σR f) d m, hR, map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hmon_coeff t d m, hslice_eq z f t.1 t.2,
      mul_comm ((f.coeff t.1).coeff t.2) (ιL _), hslice_mul]
    exact mul_comm _ _
  have hloop : ∀ f : R, IsLoopBulkSubstitution p e V f (σR f) := by
    intro f
    rw [HodgeAtoms.isLoopBulkSubstitution_iff]
    intro z
    refine ⟨loopCoeffHom p e z f, σS (loopCoeffHom p e z f), ?_, ?_⟩
    · intro d m k
      constructor
      · rw [loopCoeffHom_coeff]
      · rw [hslice z f, loopCoeffHom_coeff]
    · exact hσS_sub (loopCoeffHom p e z f)
  have hfix : ∀ a : R, (∀ d m k (z : ℤ), (d ≠ 0 ∨ m ≠ 0) →
      (((a.coeff d).coeff m).coeff k).coeff z = 0) → σR a = a := by
    intro a ha
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply HahnSeries.ext
    funext k
    apply LaurentPolynomial.ext
    intro z
    have h := HodgeAtoms.loopBulkSubstitution_const_slice_eq p e hp hfin V hV0
      a (σR a) (hloop a) z (fun d m k hdm => ha d m k z hdm)
    exact h d m k
  exact ⟨σR, σS, hσS_sub, hloop, hslice, hfix⟩

end HodgeAtoms
