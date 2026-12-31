module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.connection_recurrence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.connection_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.constant_vector

public noncomputable section
open TauCeti
namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The residue determines the entire normalized solution even when the two
Euler equations initially have different loop-constant corrections. -/
theorem eulerSolution_eq_of_residue
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (A B : Matrix K K (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))))
    (cupMat : Matrix K K ℂ) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let cup : Matrix K K R := Matrix.of fun i j => NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (cupMat i j))))
    let solves (A : Matrix K K R) :=
      ∃ C : Matrix K K R, (∀ i j, ((C i j).coeff 0).coeff 0 = 0) ∧
        (∀ i j d m k z, z ≠ 0 → coef (C i j) d m k z = 0) ∧
        ∀ i j d (m : K →₀ ℕ) k z, ((e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) * coef (A i j) d m k z =
          coef ((A * (cup + C) - cup * A) i j) d m k (z + 1)
    A.map origin = 1 → B.map origin = 1 → solves A → solves B →
    (∀ i j d m k, (d ≠ 0 ∨ m ≠ 0) → coef (A i j) d m k (-1) = coef (B i j) d m k (-1)) →
    A = B := by
  intro R origin coef cup solves hA hB hCA hCB hres
  obtain ⟨C, hC, hzC, hrA⟩ := hCA
  obtain ⟨E, hE, hzE, hrB⟩ := hCB
  have hw : ∀ (d : D) (m : K →₀ ℕ), (d ≠ 0 ∨ m ≠ 0) →
      (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ) ≠ 0 := by
    intro d m h
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    by_cases hd : d = 0
    · subst d
      rw [map_zero, zero_add]
      exact_mod_cast mt (Finsupp.degree_eq_zero_iff m).mp (h.resolve_left (not_not.mpr rfl))
    · exact (add_pos_of_pos_of_nonneg (hp d hd) (Nat.cast_nonneg _)).ne'
  have ra := (connectionRecurrence_support p e hp hfin A C cupMat
    (fun d => (e d : ℂ)) hw hA hC hzC hrA).2.2
  have rb := (connectionRecurrence_support p e hp hfin B E cupMat
    (fun d => (e d : ℂ)) hw hB hE hzE hrB).2.2
  have hCE : C = E := by
    apply loopMatrix_ext p e
    intro i j d m k z
    by_cases hz : z = 0
    · subst z
      by_cases h : d ≠ 0 ∨ m ≠ 0
      · exact (ra i j d m k h).symm.trans
          ((congrArg ((fun x : ℂ => ((e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) * x))
            (hres i j d m k h)).trans (rb i j d m k h))
      · have hd : d = 0 := Classical.byContradiction fun hd => h (.inl hd)
        have hm : m = 0 := Classical.byContradiction fun hm => h (.inr hm)
        subst d m
        rw [hC, hE]
    · exact (hzC i j d m k z hz).trans (hzE i j d m k z hz).symm
  subst E
  have h0 : ∀ i j, ((A i j).coeff 0).coeff 0 = ((B i j).coeff 0).coeff 0 := by
    intro i j
    have h := congrArg (fun M : Matrix K K R => ((M i j).coeff 0).coeff 0) (hA.trans hB.symm)
    simpa only [Matrix.map_apply, origin, NovikovSeries.coeff_single_same,
      SuperMvPowerSeries.coeff_zero_C] using h
  have hle : ∀ c : ℝ, {d | e d ≤ c}.Finite :=
    fun c => (hfin (c + 1)).subset fun d hd => lt_of_le_of_lt hd (lt_add_one c)
  exact connectionSolution_unique p e hp hle A B C h0 hC cupMat (fun d => (e d : ℂ)) hw hrA hrB

end HodgeAtoms
