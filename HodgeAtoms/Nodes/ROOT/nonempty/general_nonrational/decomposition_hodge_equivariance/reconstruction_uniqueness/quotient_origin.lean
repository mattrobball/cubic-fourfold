module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_origin_matrix
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- At the origin, the substitution and the denominator both disappear. -/
theorem loopComparison_origin
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ) (hp : ∀ d, d ≠ 0 → 0 < e d)
    (V : K → 𝒮(p,e,LaurentSeries ℂ))
    (hv : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (A Φ Ψ : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    IsUnit A → A.map origin = 1 →
    (∀ i j, IsLoopBulkSubstitution p e V ((Φ * Ring.inverse A) i j) (Ψ i j)) →
    ∀ i j, ((Ψ i j).coeff 0).coeff 0 = ((Φ i j).coeff 0).coeff 0 := by
  intro R origin hu h0 hs i j
  have ho := origin_ringHom_matrix (A := LaurentSeries (LaurentPolynomial ℂ)) p e hp
  have he : Ψ.map origin = Φ.map origin := by
    rw [loopBulkSubstitution_matrix_origin p e hp V hv _ Ψ hs, ho.2.1, (ho.2.2.2 A hu).2,
      h0, Ring.inverse_one, mul_one]
  have hh : origin (Ψ i j) = origin (Φ i j) := congrArg (fun B => B i j) he
  have h := congrArg (fun x : R => (x.coeff 0).coeff 0) hh
  simpa only [origin, NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_zero_C] using h

end HodgeAtoms
