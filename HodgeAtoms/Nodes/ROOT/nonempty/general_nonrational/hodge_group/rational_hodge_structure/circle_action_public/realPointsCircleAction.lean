module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Hodge.Realification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction_conj
@[expose] public section
open scoped DirectSum TensorProduct
open TauCeti TauCeti.Hodge
universe u
namespace HodgeAtoms.CircleAction
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ω : Conjugation W}


namespace Bigrading




/-- The weight action restricts to the real points of `ω`, as a homomorphism from the circle
to the real-linear automorphisms of the fixed real form. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.fixed_real_circle_representation"]
noncomputable def realPointsCircleAction (D : Bigrading W ω) :
    Circle →* (TauCeti.realPoints ω.toEquiv.toLinearMap ≃ₗ[ℝ]
      TauCeti.realPoints ω.toEquiv.toLinearMap) where
  toFun z := ((D.complexWeightAction z).restrictScalars ℝ).ofSubmodules _ _
    (le_antisymm
      (by
        rintro _ ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, TauCeti.mem_realPoints] at hx
        rw [TauCeti.mem_realPoints]
        change ω.toEquiv (D.complexWeightAction z x) = D.complexWeightAction z x
        rw [D.complexWeightAction_conj]
        exact congrArg _ hx)
      (fun y hy ↦ ⟨D.complexWeightAction z⁻¹ y, by
        rw [TauCeti.mem_realPoints] at hy
        rw [SetLike.mem_coe, TauCeti.mem_realPoints]
        change ω.toEquiv (D.complexWeightAction z⁻¹ y) = D.complexWeightAction z⁻¹ y
        rw [D.complexWeightAction_conj]
        exact congrArg _ hy, by
        change D.complexWeightAction z (D.complexWeightAction z⁻¹ y) = y
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl⟩))
  map_one' := by
    ext x
    simp
  map_mul' z w := by
    ext x
    simp

end Bigrading










end HodgeAtoms.CircleAction
