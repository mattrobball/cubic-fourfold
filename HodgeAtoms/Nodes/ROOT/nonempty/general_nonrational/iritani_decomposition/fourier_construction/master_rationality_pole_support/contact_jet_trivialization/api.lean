module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_trivialization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_trivialization

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Unfolding equation for `HasContactOrderGe`: over a point `t` of the base, it says that on the
fibre `P_t` there is an open neighbourhood `Ω` of the marked point on which the pulled-back ideal
of `D` is contained in the `j`-th power of the marking ideal on every affine open inside `Ω`. -/
theorem HasContactOrderGe_def {T W : Scheme.{u}} {m : ℕ} (P : PointedPrestableFamily T m)
    (idx : Fin m) (f : P.total ⟶ W) (D : W.IdealSheafData) (j : ℕ) (t : T) :
    HasContactOrderGe P idx f D j t ↔
      ∃ Ω : (P.pullback (T.fromSpecResidueField t)).total.Opens,
        Set.range ((P.pullback (T.fromSpecResidueField t)).marking idx) ⊆
          (Ω : Set (P.pullback (T.fromSpecResidueField t)).total) ∧
        ∀ W' : (P.pullback (T.fromSpecResidueField t)).total.affineOpens,
          W'.val ≤ Ω →
            (D.comap (Limits.pullback.fst P.toBase (T.fromSpecResidueField t) ≫ f)).ideal W' ≤
              (((P.pullback (T.fromSpecResidueField t)).marking idx).ker ^ j).ideal W' := by
  unfold HasContactOrderGe
  dsimp only
  exact Iff.rfl

end HodgeAtoms
