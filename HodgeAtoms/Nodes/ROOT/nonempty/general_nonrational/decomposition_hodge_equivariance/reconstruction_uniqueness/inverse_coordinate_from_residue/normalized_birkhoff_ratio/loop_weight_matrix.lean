module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
public import Mathlib.Data.Matrix.Mul

public section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The weight derivation `eulerWeightOp` satisfies the Leibniz rule for square matrices over the
Novikov super series ring: applying it entrywise to a product gives the sum of the two terms in
which it is applied to one factor. -/
theorem loopEulerWeight_matrix_mul
    {D K A : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ) (ι : ℂ →+* A)
    (w : (D × (K →₀ ℕ)) →+ ℂ)
    (X Y : Matrix K K (𝒮(p,e,A))) :
    (X * Y).map (eulerWeightOp p e ι w) =
      X.map (eulerWeightOp p e ι w) * Y +
        X * Y.map (eulerWeightOp p e ι w) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum (eulerWeightOp p e ι w) (fun k => X i k * Y k j) Finset.univ,
    Finset.sum_congr rfl (fun k _ =>
      eulerWeightOp_mul p e ι w (X i k) (Y k j)),
    Finset.sum_add_distrib]

end HodgeAtoms
