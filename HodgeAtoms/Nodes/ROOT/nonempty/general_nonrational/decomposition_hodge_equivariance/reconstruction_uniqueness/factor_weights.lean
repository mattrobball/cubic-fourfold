module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_homogeneous_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_series_homogeneous_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_weight_change
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Transport of weights through the regular and normalized factors. -/
theorem loopFactor_weights
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (gr : D →+ ℤ) (du : ℤ) (degV degE deg : K → ℤ)
    (F : K → 𝒮(p,e,LaurentSeries ℂ))
    (hf : ∀ i, ((F i).coeff 0).coeff 0 = 0)
    (Ψ M ΨF : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (hsub : ∀ i j, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j)) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let wt (w : K → ℤ) (d : D) (m : K →₀ ℕ) (k z : ℤ) :=
      gr d + m.sum (fun i a => (a : ℤ) * (2 - w i)) + du * k + 2 * z
    let hom (w s t : K → ℤ) (A : Matrix K K R) := ∀ i j d m k z,
      ((((A i j).coeff d).coeff m).coeff k).coeff z ≠ 0 → wt w d m k z = s j - t i
    let init := Ψ.map origin
    let N := Ring.inverse init * M * ΨF
    (∀ i d m k, (((F i).coeff d).coeff m).coeff k ≠ 0 → wt deg d m k 0 = 2 - degV i) →
    hom degV degV degE Ψ → hom deg degE degE M →
    IsUnit init → IsUnit ΨF → IsUnit N →
    hom deg degV degV N ∧ hom deg degV degV (Ring.inverse N) ∧
    hom deg degE degV (Ring.inverse ΨF) ∧ hom deg degV degE ΨF := by
  intro R origin wt hom init N hF hΨ hM hi hu hn
  let bulk (w : K → ℤ) : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun m => m.sum fun j a => (a : ℤ) * (2 - w j)
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b => Finsupp.sum_add_index'
        (fun _ => by rw [Nat.cast_zero, zero_mul])
        fun _ _ _ => by rw [Nat.cast_add, add_mul] }
  let W (w : K → ℤ) := gr.coprod (bulk w)
  have hq (d : D) : W degV (d,0) = W deg (d,0) := by
    change gr d + bulk degV 0 = gr d + bulk deg 0
    rw [map_zero, map_zero]
  have hv : ∀ i d m k, (((F i).coeff d).coeff m).coeff k ≠ 0 →
      W deg (d,m) + du * k = W degV (0,Finsupp.single i 1) := by
    intro i d m k h
    have hh := hF i d m k h
    unfold wt at hh
    rw [mul_zero, add_zero] at hh
    change _ = gr 0 + (Finsupp.single i (1 : ℕ)).sum (fun a b => (b : ℤ) * (2 - degV a))
    rw [map_zero, zero_add, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul]
    exact hh
  have hΨF : hom deg degV degE ΨF := fun i j =>
    loopBulkSubstitution_weight_change p e hp hfin du 2 (W degV) (W deg) hq F hf hv
      _ _ (hsub i j) _ (hΨ i j)
  have hinit : hom deg degV degE init := by
    intro i j d m k z h
    change ((((origin (Ψ i j)).coeff d).coeff m).coeff k).coeff z ≠ 0 at h
    unfold origin at h
    by_cases hd : d = 0
    · subst d
      rw [NovikovSeries.coeff_single_same] at h
      by_cases hm : m = 0
      · subst m
        rw [SuperMvPowerSeries.coeff_zero_C] at h
        have hh := hΨ i j 0 0 k z h
        simpa only [wt, Finsupp.sum_zero_index] using hh
      · rw [SuperMvPowerSeries.coeff_C_of_ne_zero hm] at h
        exact absurd rfl h
    · rw [NovikovSeries.coeff_single_of_ne hd] at h
      exact absurd rfl h
  let H (s t : K → ℤ) (A : Matrix K K R) := ∀ i j d m k z,
    ((((A i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * (2 - deg a)) + 2 * z = s j - t i
  have he (s t : K → ℤ) (A : Matrix K K R) : hom deg s t A ↔ H s t A := by
    unfold hom wt H
    simp only [add_right_comm (gr _) (Finsupp.sum _ _) (du * _)]
  have inv (s t : K → ℤ) (A : Matrix K K R) (u : IsUnit A) (h : hom deg s t A) :
      hom deg t s (Ring.inverse A) :=
    (he _ _ _).mpr (loopSeries_homogeneous_matrix_inverse p e gr du 2 (fun i => 2 - deg i)
      (s := s) (t := t) A u ((he _ _ _).mp h))
  have mul (s t u : K → ℤ) (A B : Matrix K K R) (ha : hom deg t u A) (hb : hom deg s t B) :
      hom deg s u (A * B) :=
    (he _ _ _).mpr (loopSeries_homogeneous_matrix_mul p e gr du 2 (fun i => 2 - deg i)
      (sX := t) (tX := u) (sY := s) (tY := t) rfl A B ((he _ _ _).mp ha) ((he _ _ _).mp hb))
  have hN : hom deg degV degV N :=
    mul _ _ _ _ _ (mul _ _ _ _ _ (inv _ _ _ hi hinit) hM) hΨF
  exact ⟨hN, inv _ _ _ hn hN, inv _ _ _ hu hΨF, hΨF⟩

end HodgeAtoms
