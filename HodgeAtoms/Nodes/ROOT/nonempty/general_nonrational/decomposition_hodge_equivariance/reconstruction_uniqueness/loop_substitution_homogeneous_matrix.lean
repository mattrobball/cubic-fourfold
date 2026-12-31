module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_weight

public noncomputable section

open TauCeti

namespace HodgeAtoms

local notation "S0[" p "," e "]" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) _ e

local notation "R[" p "," e "]" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ e

/-- Entrywise loop bulk substitution preserves weighted homogeneity of matrices when the
substituted family is homogeneous for the variable weights. -/
theorem loopBulkSubstitution_homogeneous_matrix
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (gr : D →+ ℤ) (du wz : ℤ) (wK : K → ℤ)
    (F : K → S0[p, e])
    (hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0)
    (hFd : ∀ (i : K) (d : D) (m : K →₀ ℕ) (k : ℤ),
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) ≠ wK i →
        (((F i).coeff d).coeff m).coeff k = 0)
    {s t : K → ℤ} (Ψ ΨF : Matrix K K (R[p, e]))
    (hsub : ∀ i j, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j))
    (hΨ : ∀ i j d m k z,
      ((((Ψ i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = s j - t i) :
    ∀ i j d m k z,
      ((((ΨF i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = s j - t i := by
  intro i j d m k z hk
  by_contra hne
  have hzero := loopBulkSubstitution_weight_zero p e hp hfin gr du wz wK hF0 hFd
    (f := Ψ i j) (out := ΨF i j) (δ := s j - t i)
    (fun d' m' k' z' hne' => by
      by_contra hcoeff
      exact hne' (hΨ i j d' m' k' z' hcoeff))
    (hsub i j) d m k z hne
  exact hk hzero

end HodgeAtoms
