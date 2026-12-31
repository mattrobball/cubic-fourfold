module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.PicardGroup.Contraction

public section

open scoped TensorProduct

/-- Contract the two determinant factors by transporting the even factor back along the
top exterior power of the differential, then evaluating. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1.data_leaf2"]
noncomputable def HodgeAtoms.affineAcyclicDeterminantTrivialization
    {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (n : ℕ) [Module.Invertible A (⋀[A]^n M)] (d : M ≃ₗ[A] N) :
    (⋀[A]^n N) ⊗[A] Module.Dual A (⋀[A]^n M) ≃ₗ[A] A :=
  TensorProduct.congr (d.exteriorPower n).symm (LinearEquiv.refl _ _) ≪≫ₗ
    TensorProduct.comm A _ _ ≪≫ₗ Module.Invertible.linearEquiv A _

theorem HodgeAtoms.affineAcyclicDeterminantTrivialization_tmul
    {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (n : ℕ) [Module.Invertible A (⋀[A]^n M)] (d : M ≃ₗ[A] N)
    (x : ⋀[A]^n N) (α : Module.Dual A (⋀[A]^n M)) :
    HodgeAtoms.affineAcyclicDeterminantTrivialization n d (x ⊗ₜ[A] α) =
      α ((d.exteriorPower n).symm x) := by
  simp [HodgeAtoms.affineAcyclicDeterminantTrivialization, Module.Invertible.linearEquiv_tmul]
