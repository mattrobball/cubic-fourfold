module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients

public noncomputable section

namespace HodgeAtoms

open scoped Classical

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- For the reconstructed loop-valued matrix `A` of a positive admissible inverse, matrix
inverse substitution covariance under `U`-conjugation by loop constants (with `U` an invertible
constant complex matrix) is inherited from the same covariance of `A⁻¹`. This packages the
`loopCoeff_subst_inv_of_pos` specialization to the reconstructed matrix, and keeps the
decidability-of-equality transport for the sum-indexed matrix type inside this lemma so that
call sites in the degeneration context need no instance transports. -/
theorem birkhoff_subst_inv_of_pos
    {ιX ιZ : ℕ → Type} (r : ℕ)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    {D : Type} [AddCommMonoid D]
    (p : Idx(ιX,ιZ,r) → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (he : ∀ C : ℝ, {d | e d < C}.Finite)
    (U : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r)) ℂ) (hU : IsUnit U)
    (A : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r))
      𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (hA : IsUnit A)
    (hposA : ∀ i j d m k (z : ℤ), z < 0 →
      ((((A i j).coeff d).coeff m).coeff k).coeff z = 0)
    (hposInv : ∀ i j d m k (z : ℤ), z < 0 →
      ((((Ring.inverse A i j).coeff d).coeff m).coeff k).coeff z = 0)
    (V : Idx(ιX,ιZ,r) → 𝒮(p,e,LaurentSeries ℂ))
    (σ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ))
    (hσ : ∀ a, NovikovSuperSubstitution p e V a (σ a))
    (hBsub : ∀ i j, IsLoopBulkSubstitution p e V ((Ring.inverse A) i j)
      ((U.map (loopConstR p e) * Ring.inverse A * (Ring.inverse U).map (loopConstR p e)) i j)) :
    ∀ i j, IsLoopBulkSubstitution p e V (A i j)
      ((U.map (loopConstR p e) * A * (Ring.inverse U).map (loopConstR p e)) i j) := by
  classical
  have hDeq : instDecidableEqSum =
      (fun a b => LinearOrder.toDecidableEq (α := Idx(ιX,ιZ,r)) a b) :=
    funext fun a => funext fun b => Subsingleton.elim _ _
  rw [hDeq] at hU hA hposInv hBsub
  have h := loopCoeff_subst_inv_of_pos p e hp he U hU A hA hposA hposInv V σ hσ hBsub
  rw [← hDeq] at h
  exact h

end HodgeAtoms
