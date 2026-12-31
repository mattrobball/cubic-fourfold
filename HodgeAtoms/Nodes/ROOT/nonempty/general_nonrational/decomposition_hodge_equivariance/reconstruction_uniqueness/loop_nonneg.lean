module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness.loop_support_matrix_mul

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_support_inverse

public noncomputable section

open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- If `a` has no negative loop coefficients and `b` is obtained from `a` by an admissible loop
bulk substitution, then `b` also has no negative loop coefficients. -/
theorem loopNonneg_subst
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (F : K → 𝒮(p, e, LaurentSeries ℂ))
    (a b : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)))
    (hab : IsLoopBulkSubstitution p e F a b)
    (ha : ∀ (d : D) (m : K →₀ ℕ) (k z : ℤ), z < 0 →
      (((a.coeff d).coeff m).coeff k).coeff z = 0) :
    ∀ (d : D) (m : K →₀ ℕ) (k z : ℤ), z < 0 →
      (((b.coeff d).coeff m).coeff k).coeff z = 0 := by
  classical
  have hzero : ∀ (V : K → 𝒮(p, e, LaurentSeries ℂ)),
      NovikovSuperSubstitution p e V
        (0 : 𝒮(p, e, LaurentSeries ℂ)) (0 : 𝒮(p, e, LaurentSeries ℂ)) := by
    intro V
    rw [NovikovSuperSubstitution_def]
    intro d n
    refine ⟨?_, ?_⟩
    · refine Set.Finite.subset (Set.finite_empty (α := D × (K →₀ ℕ))) ?_
      intro t ht
      exfalso
      apply ht
      dsimp only
      rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero, zero_mul]
    · rw [show ((0 : 𝒮(p, e, LaurentSeries ℂ)).coeff d).coeff n = 0 from by
        rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero]]
      symm
      apply finsum_eq_zero_of_forall_eq_zero
      intro t
      rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero, zero_mul]
  rw [isLoopBulkSubstitution_iff] at hab
  intro d m k z hz
  obtain ⟨az, bz, hcoeff, hsub⟩ := hab z
  have haz : az = 0 := by
    apply TauCeti.NovikovSeries.ext
    intro d'
    apply TauCeti.SuperMvPowerSeries.ext
    funext m'
    apply HahnSeries.ext
    funext k'
    rw [(hcoeff d' m' k').1, ha d' m' k' z hz,
      TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
      HahnSeries.coeff_zero]
  have hsub0 : NovikovSuperSubstitution p e F
      (0 : 𝒮(p, e, LaurentSeries ℂ)) bz := by
    simpa [haz] using hsub
  have hbz : bz = 0 :=
    NovikovSuperSubstitution_unique_output p e F
      (0 : 𝒮(p, e, LaurentSeries ℂ)) bz (0 : 𝒮(p, e, LaurentSeries ℂ))
      hsub0 (hzero F)
  rw [← (hcoeff d m k).2, hbz, TauCeti.NovikovSeries.coeff_zero,
    TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]

/-- If every coefficient of a square matrix over the loop-valued Novikov ring has no negative
loop exponent, and the inverse of its origin matrix has no negative loop exponent, then the
inverse of the matrix has no negative loop exponent. -/
theorem loopNonneg_inverse
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (A : Matrix K K 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)))
    (hA : IsUnit A)
    (hApos : ∀ i j (d : D) (m : K →₀ ℕ) (k z : ℤ), z < 0 →
      ((((A i j).coeff d).coeff m).coeff k).coeff z = 0) :
    let origin (a : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) :
        𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) :=
      NovikovSeries.single 0 (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let C : Matrix K K 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) := A.map origin
    IsUnit C →
    (∀ i j (d : D) (m : K →₀ ℕ) (k z : ℤ), z < 0 →
      ((((Ring.inverse C i j).coeff d).coeff m).coeff k).coeff z = 0) →
    ∀ i j (d : D) (m : K →₀ ℕ) (k z : ℤ), z < 0 →
      ((((Ring.inverse A i j).coeff d).coeff m).coeff k).coeff z = 0 := by
  simpa only [not_le] using
    loopSupport_inverse p e (fun z => 0 ≤ z) (fun _ _ => add_nonneg) hp hfin A hA
      (by simpa only [not_le] using hApos)

end HodgeAtoms
