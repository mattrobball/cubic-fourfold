module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.rational_form_hodge_invariant
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory MonObj TensorProduct

universe u

namespace HodgeAtoms

/-- A rational bilinear form whose complex scalar extension is invariant under the complexified
Hodge circle is invariant under the complex points of the Hodge group. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.rational_bilinear_form_hodge_invariant"]
theorem rationalBilinFormHodgeInvariant
    (H : Type) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (B : LinearMap.BilinForm ℚ H)
    (hCircle : ∀ (z : Circle) (x y : ℂ ⊗[ℚ] H),
      LinearMap.BilinForm.baseChange ℂ B (D.complexWeightAction z x) (D.complexWeightAction z y) =
        LinearMap.BilinForm.baseChange ℂ B x y) :
    letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)) :=
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).mon
    ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X)
      (α β : ℂ ⊗[ℚ] H),
      LinearMap.BilinForm.baseChange ℂ B (hodgeGroupComplexPointActionHom H D p α)
        (hodgeGroupComplexPointActionHom H D p β) = LinearMap.BilinForm.baseChange ℂ B α β := by
  intro p α β
  let asMultilinear {R M N : Type} [CommSemiring R]
      [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
      (b : LinearMap.BilinMap R M N) :
      MultilinearMap (RingHom.id R) (fun _ : Fin 2 => M) N :=
    LinearMap.uncurryLeft (M := fun _ : Fin 2 => M)
      ((MultilinearMap.ofSubsingletonₗ R (RingHom.id R) M N (0 : Fin 1)).toLinearMap.comp b)
  let FQ : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 => H) ℚ := asMultilinear B
  let FC : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 => ℂ ⊗[ℚ] H) ℂ := asMultilinear (LinearMap.BilinForm.baseChange ℂ B)
  let bas := Module.finBasis ℚ H
  let bC := Algebra.TensorProduct.basis ℂ bas
  have hCast : ∀ v : Fin 2 → H,
      FC (fun i => 1 ⊗ₜ[ℚ] v i) = algebraMap ℚ ℂ (FQ v) := by
    intro v
    change LinearMap.BilinForm.baseChange ℂ B
      (1 ⊗ₜ[ℚ] v 0) (1 ⊗ₜ[ℚ] v 1) = algebraMap ℚ ℂ (B (v 0) (v 1))
    rw [LinearMap.BilinForm.baseChange_tmul, one_mul, ← Algebra.algebraMap_eq_smul_one]
  have hext : formStabilizerScalarExtension FQ ℂ = FC := by
    apply Module.Basis.ext_multilinear (fun _ => bC)
    intro v
    have hcoord (a j : Fin (Module.finrank ℚ H)) :
        (Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ H)).coord a (bC j) =
          if a = j then 1 else 0 := by
      change bC.coord a (bC j) = _
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
    have hv : FC (fun i => bC (v i)) = algebraMap ℚ ℂ (FQ (fun i => bas (v i))) := by
      rw [show (fun i => bC (v i)) = (fun i => 1 ⊗ₜ[ℚ] bas (v i)) from
        funext (fun i => Algebra.TensorProduct.basis_apply bas (v i))]
      exact hCast (fun i => bas (v i))
    rw [hv]
    simp only [formStabilizerScalarExtension, FunLike.coe_sum, Finset.sum_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply, hcoord,
      Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff]
    simp [bas]
  have h : (∀ (z : Circle) (v : Fin 2 → ℂ ⊗[ℚ] H),
      FC (fun i =>
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) (v i)) = FC v) →
      ∀ v : Fin 2 → ℂ ⊗[ℚ] H, FC (fun i => hodgeGroupComplexPointActionHom H D p (v i)) = FC v := by
    intro hc v
    rw [← hext] at hc ⊢
    exact rationalFormHodgeInvariant H D 2 FQ hc p v
  refine h (fun s v => ?_) ![α, β]
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H
  have hAct (x : ℂ ⊗[ℚ] H) :
      D.complexWeightAction s x =
        c (((CircleAction.circle_action D s).toLinearMap.baseChange ℂ) (c.symm x)) := by
    have hx := (CircleAction.circle_action_complexification D).2 s (c.symm x)
    change D.complexWeightAction s (c (c.symm x)) = _ at hx
    rwa [c.apply_symm_apply] at hx
  change (LinearMap.BilinForm.baseChange ℂ B) (c (((CircleAction.circle_action D s).toLinearMap.baseChange ℂ) (c.symm (v 0))))
    (c (((CircleAction.circle_action D s).toLinearMap.baseChange ℂ) (c.symm (v 1)))) =
      (LinearMap.BilinForm.baseChange ℂ B) (v 0) (v 1)
  simpa only [← hAct] using hCircle s (v 0) (v 1)

end HodgeAtoms
