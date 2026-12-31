module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public noncomputable section

open TauCeti

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- If the origin value of a square matrix over the completed bulk ring is invertible, then the
matrix divided by its origin value has origin value one. -/
theorem originNormalizedMatrix_origin
    {D K A : Type} [AddCommMonoid D] [LinearOrder K] {inst : DecidableEq K} [Fintype K]
    [CommRing A] (p : K → ZMod 2) (e : D →+ ℝ) (hp : ∀ d, d ≠ 0 → 0 < e d)
    (T : Matrix K K 𝒮(p, e, A)) :
    let origin (a : 𝒮(p, e, A)) : 𝒮(p, e, A) :=
      NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))
    IsUnit (T.map origin) → (Ring.inverse (T.map origin) * T).map origin = 1 := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  intro origin hT
  have hhom := origin_ringHom_matrix (A := A) p e hp
  have hTT : (T.map origin).map origin = T.map origin := Matrix.ext fun i j => hhom.1 (T i j)
  have h1 := hhom.2.1 (Ring.inverse (T.map origin)) T
  have h2 := (hhom.2.2.2 (T.map origin) hT).2
  have h3 : (Ring.inverse (T.map origin)).map origin = Ring.inverse (T.map origin) :=
    h2.trans (congrArg Ring.inverse hTT)
  exact h1.trans ((congrArg (· * T.map origin) h3).trans
    (Ring.inverse_mul_cancel (T.map origin) hT))

end HodgeAtoms
