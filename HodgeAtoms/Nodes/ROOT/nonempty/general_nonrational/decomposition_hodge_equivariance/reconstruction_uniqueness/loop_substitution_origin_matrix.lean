module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public noncomputable section

open TauCeti

namespace HodgeAtoms

local notation "LoopSeries[" parity "," energy "]" =>
  NovikovSeries (SuperMvPowerSeries parity (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ energy

/-- Entrywise loop bulk substitution by a family vanishing at the origin preserves the origin
projection of a matrix. -/
theorem loopBulkSubstitution_matrix_origin
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (F : K → NovikovSeries (SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D e)
    (hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0)
    (Ψ ΨF : Matrix K K (LoopSeries[p, e]))
    (h : ∀ i j, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j)) :
    let origin (a : LoopSeries[p, e]) : LoopSeries[p, e] :=
      NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id
        (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
        ((a.coeff 0).coeff 0))
    ΨF.map origin = Ψ.map origin := by
  intro origin
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.map_apply]
  have hEntry := loopBulkSubstitution_origin p e hp F hF0 (Ψ i j) (ΨF i j) (h i j)
  dsimp only [origin]
  rw [hEntry]

end HodgeAtoms
