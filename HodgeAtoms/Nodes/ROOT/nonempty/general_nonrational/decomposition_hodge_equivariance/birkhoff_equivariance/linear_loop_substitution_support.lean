module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.linear_loop_substitution

public noncomputable section

open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Support and normalization conditions on `neg`, `pos`, `norm` matrix supports are preserved by
linear loop bulk substitution and by conjugation with a constant change-of-variable matrix. -/
theorem linearLoopBulkSubstitution_support
    {K D : Type} [Fintype K] [DecidableEq K] [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (U : Matrix K K ℂ) (hU : IsUnit U)
    (σR : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) →+*
      𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (σS : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ))
    (hslice : ∀ (z : ℤ) (f : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))),
      σS (loopCoeffHom p e z f) =
        loopCoeffHom p e z (σR f)) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let T := U.map (loopConstR p e)
    let Ti := (Ring.inverse U).map (loopConstR p e)
    (∀ a : R, (∀ d m k (z : ℤ), 0 < z →
        ((((a.coeff d).coeff m).coeff k).coeff z) = 0) →
      ∀ d m k (z : ℤ), 0 < z →
        ((((σR a).coeff d).coeff m).coeff k).coeff z = 0) ∧
    (∀ a : R, (∀ d m k (z : ℤ), z < 0 →
        ((((a.coeff d).coeff m).coeff k).coeff z) = 0) →
      ∀ d m k (z : ℤ), z < 0 →
        ((((σR a).coeff d).coeff m).coeff k).coeff z = 0) ∧
    (∀ a : R, (∀ d m k,
        ((((a.coeff d).coeff m).coeff k).coeff 0) =
          ((((1 : R).coeff d).coeff m).coeff k).coeff 0) →
      ∀ d m k,
        ((((σR a).coeff d).coeff m).coeff k).coeff 0 =
          ((((1 : R).coeff d).coeff m).coeff k).coeff 0) ∧
    (∀ A : Matrix K K R,
      (∀ i j d m k (z : ℤ), 0 < z →
        ((((A i j).coeff d).coeff m).coeff k).coeff z = 0) →
      ∀ i j d m k (z : ℤ), 0 < z →
        (((((T * A * Ti) i j).coeff d).coeff m).coeff k).coeff z = 0) ∧
    (∀ A : Matrix K K R,
      (∀ i j d m k (z : ℤ), z < 0 →
        ((((A i j).coeff d).coeff m).coeff k).coeff z = 0) →
      ∀ i j d m k (z : ℤ), z < 0 →
        (((((T * A * Ti) i j).coeff d).coeff m).coeff k).coeff z = 0) ∧
    (∀ A : Matrix K K R,
      (∀ i j d m k,
        ((((A i j).coeff d).coeff m).coeff k).coeff 0 =
          (((((1 : Matrix K K R) i j).coeff d).coeff m).coeff k).coeff 0) →
      ∀ i j d m k,
        (((((T * A * Ti) i j).coeff d).coeff m).coeff k).coeff 0 =
          (((((1 : Matrix K K R) i j).coeff d).coeff m).coeff k).coeff 0) := by
  classical
  intro R T Ti
  let S₀ := 𝒮(p,e,LaurentSeries ℂ)
  have hzero_of_slice : ∀ (z : ℤ) (a : R),
      (∀ d m k, ((((a.coeff d).coeff m).coeff k).coeff z) = 0) →
      loopCoeffHom p e z a = 0 := by
    intro z a ha
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply HahnSeries.ext
    funext k
    rw [loopCoeffHom_coeff, TauCeti.NovikovSeries.coeff_zero,
      TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
    exact ha d m k
  have hneg_sigma : ∀ a : R,
      (∀ d m k (z : ℤ), 0 < z →
        ((((a.coeff d).coeff m).coeff k).coeff z) = 0) →
      ∀ d m k (z : ℤ), 0 < z →
        ((((σR a).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro a ha d m k z hz
    have hzslice : loopCoeffHom p e z a = 0 :=
      hzero_of_slice z a (fun d' m' k' => ha d' m' k' z hz)
    have h := hslice z a
    rw [hzslice, map_zero] at h
    have h' := congrArg (fun s : S₀ => ((s.coeff d).coeff m).coeff k) h.symm
    rw [loopCoeffHom_coeff, TauCeti.NovikovSeries.coeff_zero,
      TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero] at h'
    exact h'
  have hpos_sigma : ∀ a : R,
      (∀ d m k (z : ℤ), z < 0 →
        ((((a.coeff d).coeff m).coeff k).coeff z) = 0) →
      ∀ d m k (z : ℤ), z < 0 →
        ((((σR a).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro a ha d m k z hz
    have hzslice : loopCoeffHom p e z a = 0 :=
      hzero_of_slice z a (fun d' m' k' => ha d' m' k' z hz)
    have h := hslice z a
    rw [hzslice, map_zero] at h
    have h' := congrArg (fun s : S₀ => ((s.coeff d).coeff m).coeff k) h.symm
    rw [loopCoeffHom_coeff, TauCeti.NovikovSeries.coeff_zero,
      TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero] at h'
    exact h'
  have h1R : loopCoeffHom p e 0 (1 : R) = 1 := by
    rw [show (1 : R) = loopConstR p e 1 from (map_one (loopConstR p e)).symm,
      loopCoeffHom_const]
    simp
  have hnorm_sigma : ∀ a : R,
      (∀ d m k,
        ((((a.coeff d).coeff m).coeff k).coeff 0) =
          ((((1 : R).coeff d).coeff m).coeff k).coeff 0) →
      ∀ d m k,
        ((((σR a).coeff d).coeff m).coeff k).coeff 0 =
          ((((1 : R).coeff d).coeff m).coeff k).coeff 0 := by
    intro a ha d m k
    have h0 : loopCoeffHom p e 0 a = loopCoeffHom p e 0 (1 : R) := by
      apply TauCeti.NovikovSeries.ext
      intro d'
      apply TauCeti.SuperMvPowerSeries.ext
      funext m'
      apply HahnSeries.ext
      funext k'
      rw [loopCoeffHom_coeff, loopCoeffHom_coeff]
      exact ha d' m' k'
    have heq : loopCoeffHom p e 0 (σR a) = loopCoeffHom p e 0 (1 : R) := by
      calc loopCoeffHom p e 0 (σR a)
          = σS (loopCoeffHom p e 0 a) := (hslice 0 a).symm
        _ = σS (loopCoeffHom p e 0 (1 : R)) := by rw [h0]
        _ = loopCoeffHom p e 0 (σR (1 : R)) := hslice 0 (1 : R)
        _ = loopCoeffHom p e 0 (1 : R) := by rw [map_one σR]
    have hcoef := congrArg (fun s : S₀ => ((s.coeff d).coeff m).coeff k) heq
    rw [loopCoeffHom_coeff, loopCoeffHom_coeff] at hcoef
    exact hcoef
  have hconj_map : ∀ (z : ℤ) (A : Matrix K K R),
      (T * A * Ti).map (loopCoeffHom p e z) =
        U.map (loopConstS p e) * A.map (loopCoeffHom p e z) *
          (Ring.inverse U).map (loopConstS p e) := by
    intro z A
    exact loopCoeffHom_map_conj p e z U (Ring.inverse U) A
  have hneg_conj : ∀ A : Matrix K K R,
      (∀ i j d m k (z : ℤ), 0 < z →
        ((((A i j).coeff d).coeff m).coeff k).coeff z = 0) →
      ∀ i j d m k (z : ℤ), 0 < z →
        (((((T * A * Ti) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro A hA i j d m k z hz
    have hA0 : A.map (loopCoeffHom p e z) = 0 := by
      apply Matrix.ext
      intro i' j'
      apply hzero_of_slice z (A i' j')
      intro d' m' k'
      exact hA i' j' d' m' k' z hz
    have hmap0 : (T * A * Ti).map (loopCoeffHom p e z) = 0 := by
      rw [hconj_map z A, hA0]
      simp
    have hentry : loopCoeffHom p e z ((T * A * Ti) i j) = 0 := by
      have h := congrArg (fun M : Matrix K K S₀ => M i j) hmap0
      simpa [Matrix.map_apply] using h
    rw [← loopCoeffHom_coeff p e z ((T * A * Ti) i j) d m k, hentry]
    rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
      HahnSeries.coeff_zero]
  have hpos_conj : ∀ A : Matrix K K R,
      (∀ i j d m k (z : ℤ), z < 0 →
        ((((A i j).coeff d).coeff m).coeff k).coeff z = 0) →
      ∀ i j d m k (z : ℤ), z < 0 →
        (((((T * A * Ti) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro A hA i j d m k z hz
    have hA0 : A.map (loopCoeffHom p e z) = 0 := by
      apply Matrix.ext
      intro i' j'
      apply hzero_of_slice z (A i' j')
      intro d' m' k'
      exact hA i' j' d' m' k' z hz
    have hmap0 : (T * A * Ti).map (loopCoeffHom p e z) = 0 := by
      rw [hconj_map z A, hA0]
      simp
    have hentry : loopCoeffHom p e z ((T * A * Ti) i j) = 0 := by
      have h := congrArg (fun M : Matrix K K S₀ => M i j) hmap0
      simpa [Matrix.map_apply] using h
    rw [← loopCoeffHom_coeff p e z ((T * A * Ti) i j) d m k, hentry]
    rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
      HahnSeries.coeff_zero]
  have hone_map : (1 : Matrix K K R).map (loopCoeffHom p e 0) = (1 : Matrix K K S₀) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.map_apply, Matrix.one_apply_eq, Matrix.one_apply_eq, h1R]
    · rw [Matrix.map_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
      exact map_zero _
  have hnorm_conj : ∀ A : Matrix K K R,
      (∀ i j d m k,
        ((((A i j).coeff d).coeff m).coeff k).coeff 0 =
          (((((1 : Matrix K K R) i j).coeff d).coeff m).coeff k).coeff 0) →
      ∀ i j d m k,
        (((((T * A * Ti) i j).coeff d).coeff m).coeff k).coeff 0 =
          (((((1 : Matrix K K R) i j).coeff d).coeff m).coeff k).coeff 0 := by
    intro A hA i j d m k
    have hAmap : A.map (loopCoeffHom p e 0) = (1 : Matrix K K S₀) := by
      apply Matrix.ext
      intro i' j'
      rw [Matrix.map_apply]
      have hcA : loopCoeffHom p e 0 (A i' j') =
          loopCoeffHom p e 0 ((1 : Matrix K K R) i' j') := by
        apply TauCeti.NovikovSeries.ext
        intro d'
        apply TauCeti.SuperMvPowerSeries.ext
        funext m'
        apply HahnSeries.ext
        funext k'
        rw [loopCoeffHom_coeff, loopCoeffHom_coeff]
        exact hA i' j' d' m' k'
      rw [hcA]
      have hone_entry : loopCoeffHom p e 0 ((1 : Matrix K K R) i' j') =
          (1 : Matrix K K S₀) i' j' := by
        have h := congrArg (fun M : Matrix K K S₀ => M i' j') hone_map
        simpa [Matrix.map_apply] using h
      exact hone_entry
    have hCSmul : U.map (loopConstS p e) * (Ring.inverse U).map (loopConstS p e) = 1 := by
      rw [← RingHom.mapMatrix_apply (loopConstS p e) U,
        ← RingHom.mapMatrix_apply (loopConstS p e) (Ring.inverse U),
        ← map_mul, Ring.mul_inverse_cancel U hU, map_one]
    have hmap1 : (T * A * Ti).map (loopCoeffHom p e 0) = 1 := by
      rw [hconj_map 0 A, hAmap]
      simpa using hCSmul
    have hentry : loopCoeffHom p e 0 ((T * A * Ti) i j) = (1 : Matrix K K S₀) i j := by
      have h := congrArg (fun M : Matrix K K S₀ => M i j) hmap1
      simpa [Matrix.map_apply] using h
    have hone_entry : loopCoeffHom p e 0 ((1 : Matrix K K R) i j) =
        (1 : Matrix K K S₀) i j := by
      have h := congrArg (fun M : Matrix K K S₀ => M i j) hone_map
      simpa [Matrix.map_apply] using h
    rw [← loopCoeffHom_coeff p e 0 ((T * A * Ti) i j) d m k,
      ← loopCoeffHom_coeff p e 0 ((1 : Matrix K K R) i j) d m k,
      hentry, hone_entry]
  exact ⟨hneg_sigma, hpos_sigma, hnorm_sigma, hneg_conj, hpos_conj, hnorm_conj⟩

end HodgeAtoms
