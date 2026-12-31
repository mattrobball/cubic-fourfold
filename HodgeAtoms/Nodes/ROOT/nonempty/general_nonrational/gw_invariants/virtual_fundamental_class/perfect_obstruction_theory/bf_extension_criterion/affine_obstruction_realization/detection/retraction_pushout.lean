module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_square_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_kernel

public noncomputable section

open CategoryTheory AlgebraicGeometry

open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

/-- If `j : U ⟶ Q` has a retraction `r : Q ⟶ U` and `k : Q ⟶ V` is a square-zero
thickening of affine schemes, then the pushout of `k` and `r` is affine, its other leg is a
square-zero thickening, the retraction gives the triangle `(j ≫ k) ≫ b = l`, and a global
function on `V` vanishes after `k` exactly when it is the image of a unique element of the
kernel of `l`. -/
theorem affineObstruction_retraction_pushout {U Q V : Scheme.{u}}
    [IsAffine U] [IsAffine Q] [IsAffine V]
    (j : U ⟶ Q) (k : Q ⟶ V) (hk : IsSquareZeroThickening k)
    (r : Q ⟶ U) (hr : j ≫ r = 𝟙 U) [IsAffineHom r] :
    ∃ (W : Scheme.{u}) (_ : IsAffine W) (b : V ⟶ W) (l : U ⟶ W),
      IsPushout k r b l ∧ IsSquareZeroThickening l ∧ (j ≫ k) ≫ b = l ∧
        ∀ x : Γ(V, ⊤), k.appTop x = 0 ↔
          ∃! y : RingHom.ker l.appTop.hom, b.appTop y.val = x := by
  obtain ⟨W, hW, b, l, hpush, hsq⟩ := affinePushout_squareZero k r hk
  refine ⟨W, hW, b, l, hpush, hsq, ?_, ?_⟩
  · calc
      (j ≫ k) ≫ b = j ≫ (k ≫ b) := Category.assoc _ _ _
      _ = j ≫ (r ≫ l) := by rw [hpush.w]
      _ = (j ≫ r) ≫ l := (Category.assoc _ _ _).symm
      _ = l := by rw [hr, Category.id_comp]
  · intro x
    constructor
    · intro hx
      have hbij := pushout_appTop_ker_bijective
        (T := Q) (T' := V) (U := U) (U' := W)
        (i := k) (a := r) (b := b) (j := l) hk hpush
      obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
      have hval : b.appTop y.val = x := by
        simpa using congrArg Subtype.val hy
      refine ⟨y, hval, ?_⟩
      intro y' hy'
      apply hbij.1
      apply Subtype.ext
      show b.appTop y'.val = b.appTop y.val
      rw [hy', hval]
    · rintro ⟨y, hy, -⟩
      have hzero : k.appTop.hom (b.appTop.hom y.1) = 0 :=
        appTop_ker_map hpush.w.symm y
      rw [← hy]
      exact hzero

end HodgeAtoms.Stack
