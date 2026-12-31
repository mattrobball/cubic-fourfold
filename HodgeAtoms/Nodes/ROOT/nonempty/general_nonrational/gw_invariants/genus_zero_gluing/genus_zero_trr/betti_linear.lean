module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_integer
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv

public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.WeilCohomology
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BettiWeil Chow.StacksHomotopyBridge

set_option backward.isDefEq.respectTransparency false

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)

/-- Rational extension of the normalized cycle map in dimension k. -/
@[blueprint "HodgeAtoms.trrBetti_linear"]
def trrBetti_linear (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (c k : ℤ) :
    TensorProduct ℤ ℚ (ChowGroup X.obj.left k) →ₗ[ℚ] OrdinaryCohomologyRing (ComplexPoint X.obj) ℚ :=
  LinearMap.liftBaseChange ℚ ((trrBetti_class X c).comp
    ((chowGroupToCodimension X.obj.hom k c).comp
      (tauCeti_chowEquiv X.obj.hom k).toAddMonoidHom)).toIntLinearMap

/-- Evaluation on a generator of the scalar extension. -/
@[blueprint "HodgeAtoms.trrBetti_linear_tmul"]
theorem trrBetti_linear_tmul (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (c k : ℤ)
    (x : ChowGroup X.obj.left k) :
    trrBetti_linear X c k (1 ⊗ₜ[ℤ] x) =
      trrBetti_class X c (chowGroupToCodimension X.obj.hom k c (tauCeti_chowEquiv X.obj.hom k x)) := by
  rw [trrBetti_linear, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- Rational cycle classes remain central in total cohomology. -/
@[blueprint "HodgeAtoms.trrBetti_linear_comm"]
theorem trrBetti_linear_comm (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (c k : ℤ)
    (x : TensorProduct ℤ ℚ (ChowGroup X.obj.left k)) (A : OrdinaryCohomologyRing (ComplexPoint X.obj) ℚ) :
    trrBetti_linear X c k x * A = A * trrBetti_linear X c k x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | tmul a x =>
    rw [show a ⊗ₜ[ℤ] x = a • ((1 : ℚ) ⊗ₜ[ℤ] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, smul_mul_assoc, mul_smul_comm, trrBetti_linear_tmul]
    exact congrArg (a • ·) (trrBetti_class_comm X c _ A)

/-- Pairing against any rational cycle is integration against its normalized class. -/
@[blueprint "HodgeAtoms.trrBetti_linear_pair"]
theorem trrBetti_linear_pair (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left] [IsLocallyNoetherian X.obj.left]
    [IsProjective X.obj.hom] [LocallyOfFiniteType (X.obj.left ↘ Spec (.of ℂ))]
    (m : ℕ) [SmoothOfRelativeDimension m X.obj.hom] [Smooth X.obj.hom] (c k : ℤ)
    (h : c + k = m) (x : TensorProduct ℤ ℚ (ChowGroup X.obj.left k))
    (A : OrdinaryCohomologyRing (ComplexPoint X.obj) ℚ) :
    totalMixedKroneckerPairing ℚ (bettiSpace X) A (projectiveCycleClassTotal X.obj k x) =
      ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * m)
        ((trrBetti_linear X c k x * A) (2 * m))).hom (rationalFundamentalClass m X.obj) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, map_add, add_mul, DirectSum.add_apply, map_add, hx, hy]
    rfl
  | tmul a x =>
    have e := trrBetti_class_int X m c k h (tauCeti_chowEquiv X.obj.hom k x) A
    dsimp only at e
    rw [AddEquiv.symm_apply_apply] at e
    rw [show a ⊗ₜ[ℤ] x = a • ((1 : ℚ) ⊗ₜ[ℤ] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul, map_smul, smul_mul_assoc, DirectSum.smul_apply, map_smul,
      trrBetti_linear_tmul, e]
    rfl

end HodgeAtoms
