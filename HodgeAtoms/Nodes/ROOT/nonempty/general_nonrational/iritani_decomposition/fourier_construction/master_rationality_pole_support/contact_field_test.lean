module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_trivialization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_trivialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stalk_order
import Mathlib.AlgebraicGeometry.ResidueField

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Over a field `K`, the contact-order-at-least-`j` condition for a pointed prestable family `P`
over `Spec K` along an effective Cartier divisor `D` at the closed point is equivalent to the
stalk ideal of `D.comap f` at the marked point lying in the `j`-th power of the maximal ideal. -/
theorem HasContactOrderGe_iff_stalkIdeal
    {K : Type u} [Field K] {W : Scheme.{u}} {m : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) m) (idx : Fin m)
    (f : P.total ⟶ W) (D : W.IdealSheafData) (hD : D.IsEffectiveCartier) (j : ℕ) :
    HasContactOrderGe P idx f D j (IsLocalRing.closedPoint K) ↔
      (D.comap f).stalkIdeal (P.marking idx (IsLocalRing.closedPoint K)) ≤
        IsLocalRing.maximalIdeal
          (P.total.presheaf.stalk (P.marking idx (IsLocalRing.closedPoint K))) ^ j := by
  let φ : Spec ((Spec (.of K)).residueField (IsLocalRing.closedPoint K)) ⟶ Spec (.of K) :=
    (Spec (.of K)).fromSpecResidueField (IsLocalRing.closedPoint K)
  exact (HasContactOrderGe_def P idx f D j (IsLocalRing.closedPoint K)).trans
    ((pointedPrestableFamily_contact_le_pow_iff_stalkIdeal_le_pow
      (P.pullback φ) idx (Limits.pullback.fst P.toBase φ ≫ f) D hD j).trans
      ((pointedPrestableFamily_contact_stalkIdeal_baseChange P idx f D φ).1 j))

end HodgeAtoms
