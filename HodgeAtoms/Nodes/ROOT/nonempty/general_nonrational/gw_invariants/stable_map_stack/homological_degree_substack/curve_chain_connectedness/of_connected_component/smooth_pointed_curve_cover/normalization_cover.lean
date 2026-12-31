module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.normalization_cover.normal_affine_curve_finite_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.normalization_cover.dedekind_finite_type_smooth_rel_dim_one
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace HodgeAtoms.ConnectedCurveChain

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.normalization_cover"]
theorem affine_integral_curve_normalization_cover
    (D : Over (Spec (CommRingCat.of ℂ)))
    (h_affine : IsAffine D.left)
    (h_integral : IsIntegral D.left)
    (h_locally_finite_type : LocallyOfFiniteType D.hom)
    (h_quasi_compact : QuasiCompact D.hom)
    (h_dimension : topologicalKrullDim D.left = 1) :
    ∃ B : Over (Spec (CommRingCat.of ℂ)),
      IsAffine B.left ∧ IsIntegral B.left ∧ LocallyOfFiniteType B.hom ∧
      QuasiCompact B.hom ∧ SmoothOfRelativeDimension 1 B.hom ∧
      ∃ ν : B ⟶ D, IsFinite ν.left ∧ Function.Surjective ν.left := by
  classical
  let : IsAffine D.left := h_affine
  let : IsIntegral D.left := h_integral
  let : LocallyOfFiniteType D.hom := h_locally_finite_type
  let : QuasiCompact D.hom := h_quasi_compact
  let A : Type := Γ(D.left, ⊤)
  let α : CommRingCat.of ℂ ⟶ CommRingCat.of A :=
    Spec.homEquiv (D.left.isoSpec.inv ≫ D.hom)
  let : Algebra ℂ A := α.hom.toAlgebra
  have hα : Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      D.left.isoSpec.inv ≫ D.hom := Spec.homEquiv.symm_apply_apply _
  have hA_finite_type : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) := by
    rw [hα]
    infer_instance
  let : Algebra.FiniteType ℂ A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hA_finite_type)
  have hA_dimension : ringKrullDim A = 1 := by
    have hdim := (IsHomeomorph.topologicalKrullDim_eq
      D.left.isoSpec.hom D.left.isoSpec.hom.homeomorph.isHomeomorph).symm.trans h_dimension
    change topologicalKrullDim (PrimeSpectrum A) = 1 at hdim
    rwa [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hdim
  let R := integralClosure A (FractionRing A)
  obtain ⟨hR_finite, hR_dedekind⟩ := normal_affine_curve_finite_cover A hA_dimension
  let : Module.Finite A R := hR_finite
  let : IsDedekindDomain R := hR_dedekind
  let : Algebra ℂ R := Algebra.compHom R (algebraMap ℂ A)
  let : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
  have hinj : Function.Injective (algebraMap A R) := by
    intro x y hxy
    apply IsFractionRing.injective A (FractionRing A)
    exact congrArg Subtype.val hxy
  let : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hinj
  let : Algebra.FiniteType ℂ R := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℂ A) (inferInstance : Algebra.FiniteType A R)
  have hR_not_field : ¬ IsField R := by
    intro hfield
    have hA_field : IsField A := isField_of_isIntegral_of_isField hinj hfield
    have hzero := ringKrullDim_eq_zero_of_isField hA_field
    rw [hA_dimension] at hzero
    exact one_ne_zero hzero
  let β : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A R))
  have hβ_finite : IsFinite β := IsFinite.SpecMap_iff _ |>.mpr
    (RingHom.finite_algebraMap.mpr hR_finite)
  let : IsFinite β := hβ_finite
  let b : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  have hb : β ≫ D.left.isoSpec.inv ≫ D.hom = b := by
    rw [← hα, ← Spec.map_comp]
    rfl
  let B : Over (Spec (CommRingCat.of ℂ)) := Over.mk b
  let ν : B ⟶ D := Over.homMk (β ≫ D.left.isoSpec.inv) hb
  have hν_finite : IsFinite ν.left := by
    change IsFinite (β ≫ D.left.isoSpec.inv)
    infer_instance
  have hν_surjective : Function.Surjective ν.left := by
    have hβ_surjective : Function.Surjective β := Algebra.IsIntegral.comap_surjective A R
    exact D.left.isoSpec.inv.homeomorph.surjective.comp hβ_surjective
  have hB_finite_type : LocallyOfFiniteType B.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hB_quasi_compact : QuasiCompact B.hom := by
    change QuasiCompact b
    rw [← hb]
    infer_instance
  have hB_affine : IsAffine B.left := by
    change IsAffine (Spec (CommRingCat.of R))
    infer_instance
  have hB_integral : IsIntegral B.left := by
    change IsIntegral (Spec (CommRingCat.of R))
    infer_instance
  exact ⟨B, hB_affine, hB_integral, hB_finite_type, hB_quasi_compact,
    dedekind_finite_type_smooth_rel_dim_one R hR_not_field, ν, hν_finite, hν_surjective⟩

end HodgeAtoms.ConnectedCurveChain

end
