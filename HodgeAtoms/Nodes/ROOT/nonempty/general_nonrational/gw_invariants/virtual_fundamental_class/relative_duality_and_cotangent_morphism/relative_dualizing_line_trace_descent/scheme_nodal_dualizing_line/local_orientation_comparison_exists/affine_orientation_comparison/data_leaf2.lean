module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_two_term_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1.data_leaf2
public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
public import TauCeti.RingTheory.PicardGroup.Contraction

public section

open CategoryTheory
open scoped TensorProduct

universe u

/-- The determinant of a surjective two-term quasi-isomorphism by kernel-first wedges
and evaluation. The degree `0` inclusion of the kernel uses the actual differential. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf2"]
noncomputable def HodgeAtoms.affineSurjectiveTwoTermDetIso
    {A : Type u} [CommRing A] {K L : CochainComplex (ModuleCat.{u} A) ℤ}
    {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
    (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom) :
    (⋀[A]^k₀ (K.X 0)) ⊗[A] Module.Dual A (⋀[A]^k₁ (K.X (-1))) ≃ₗ[A]
      (⋀[A]^l₀ (L.X 0)) ⊗[A] Module.Dual A (⋀[A]^l₁ (L.X (-1))) := by
  classical
  by_cases hA : Subsingleton A
  · letI := hA
    exact default
  letI : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  let M := LinearMap.ker (f.f (-1)).hom
  have h := HodgeAtoms.affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
  letI : Module.Finite A M := h.1
  letI : Module.Projective A M := h.2.1
  let m := Classical.choose h.2.2.2.2
  obtain ⟨hk₀, hk₁, hm⟩ := Classical.choose_spec h.2.2.2.2
  letI := hL.finite₀
  letI := hL.projective₀
  letI := hL.finite₁
  letI := hL.projective₁
  let w₀ := HodgeAtoms.sesDetIso hm hL.rank₀ ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom
    h.2.2.1 h.2.2.2.1 hs₀
  let w₁ := HodgeAtoms.sesDetIso hm hL.rank₁ M.subtype (f.f (-1)).hom Subtype.val_injective
    (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
  letI := exteriorPower.invertible_of_rankAtStalk_eq hm
  letI := exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
  let cast₀ : (⋀[A]^k₀ (K.X 0)) ≃ₗ[A] (⋀[A]^(m + l₀) (K.X 0)) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[A]^n (K.X 0))) hk₀.symm)
  let cast₁ : (⋀[A]^(m + l₁) (K.X (-1))) ≃ₗ[A] (⋀[A]^k₁ (K.X (-1))) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[A]^n (K.X (-1)))) hk₁)
  exact TensorProduct.congr (cast₀ ≪≫ₗ w₀.symm)
      (cast₁.dualMap ≪≫ₗ w₁.dualMap ≪≫ₗ (TensorProduct.dualDistribEquiv A (⋀[A]^m M) (⋀[A]^l₁ (L.X (-1)))).symm) ≪≫ₗ
    TensorProduct.tensorTensorTensorComm A _ _ _ _ ≪≫ₗ
    TensorProduct.congr
      (HodgeAtoms.affineAcyclicDeterminantTrivialization m (LinearEquiv.refl A M)) (.refl A _) ≪≫ₗ
    TensorProduct.lid A _

theorem HodgeAtoms.affineSurjectiveTwoTermDetIso_tmul
    {A : Type u} [CommRing A] [Nontrivial A]
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
    (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom) :
    let M := LinearMap.ker (f.f (-1)).hom
    let h := HodgeAtoms.affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
    letI : Module.Finite A M := h.1
    letI : Module.Projective A M := h.2.1
    let m := Classical.choose h.2.2.2.2
    let hspec := Classical.choose_spec h.2.2.2.2
    letI := hL.finite₀
    letI := hL.projective₀
    letI := hL.finite₁
    letI := hL.projective₁
    let w₀ := HodgeAtoms.sesDetIso hspec.2.2 hL.rank₀ ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom
      h.2.2.1 h.2.2.2.1 hs₀
    let w₁ := HodgeAtoms.sesDetIso hspec.2.2 hL.rank₁ M.subtype (f.f (-1)).hom Subtype.val_injective
      (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
    let cast₀ : (⋀[A]^k₀ (K.X 0)) ≃ₗ[A] (⋀[A]^(m + l₀) (K.X 0)) :=
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[A]^n (K.X 0))) hspec.1.symm)
    let cast₁ : (⋀[A]^(m + l₁) (K.X (-1))) ≃ₗ[A] (⋀[A]^k₁ (K.X (-1))) :=
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[A]^n (K.X (-1)))) hspec.2.1)
    letI := exteriorPower.invertible_of_rankAtStalk_eq hspec.2.2
    letI := exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
    ∀ (x₀ : ⋀[A]^m M) (z₀ : ⋀[A]^l₀ (L.X 0))
      (α : Module.Dual A (⋀[A]^m M)) (β : Module.Dual A (⋀[A]^l₁ (L.X (-1)))),
      HodgeAtoms.affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁
        ((cast₀.symm (w₀ (x₀ ⊗ₜ[A] z₀))) ⊗ₜ[A]
          ((cast₁.dualMap ≪≫ₗ w₁.dualMap ≪≫ₗ
            (TensorProduct.dualDistribEquiv A (⋀[A]^m M) (⋀[A]^l₁ (L.X (-1)))).symm).symm
              (α ⊗ₜ[A] β))) =
      (α x₀) • (z₀ ⊗ₜ[A] β) := by
  dsimp only
  intro x₀ z₀ α β
  have hA : ¬ Subsingleton A := not_subsingleton_iff_nontrivial.mpr inferInstance
  unfold HodgeAtoms.affineSurjectiveTwoTermDetIso
  rw [dite_eq_right hA]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
    TensorProduct.tensorTensorTensorComm_tmul, LinearEquiv.refl_apply,
    TensorProduct.lid_tmul, HodgeAtoms.affineAcyclicDeterminantTrivialization_tmul]
  congr 2
  change exteriorPower.map _ LinearMap.id x₀ = x₀
  simp
