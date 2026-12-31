module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.RingTheory.Ideal.AssociatedGraded.SymmetricAlgebra
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

/-- The base-changed graded map defining the affine chart is bijective when the
conormal comparison is an isomorphism. -/
@[blueprint "blowup_chart_graded_bijective"]
theorem HodgeAtoms.blowup_chart_graded_bijective
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (hU : HodgeAtoms.ConormalComparisonIso (I.ideal U)) :
    let A := Γ(X, U)
    let J := I.ideal U
    let S := A ⧸ J
    let σ := SymmetricAlgebra.grading A Γ(I.toModules, U)
    let ρ := reesAlgebra.grading J
    let f₀ := (TauCeti.GradedAlgebra.baseChangeMap S ρ).comp (I.symToRees U)
    let f := TauCeti.GradedAlgebra.baseChangeLift σ f₀ (by
      intro a
      change TauCeti.GradedAlgebra.baseChangeMap S ρ
        (I.symToRees U (algebraMap _ _ a)) = _
      rw [I.symToRees_algebraMap]
      simp only [TauCeti.GradedAlgebra.baseChangeMap_apply]
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm)
    Function.Bijective f := by
  set A := Γ(X, U) with hA
  set J := I.ideal U with hJ
  set S := A ⧸ J with hS
  set σ := SymmetricAlgebra.grading A Γ(I.toModules, U) with hσ
  set ρ := reesAlgebra.grading J with hρ
  set f₀ := (TauCeti.GradedAlgebra.baseChangeMap S ρ).comp (I.symToRees U) with hf₀
  set f := TauCeti.GradedAlgebra.baseChangeLift σ f₀ (by
      intro a
      change TauCeti.GradedAlgebra.baseChangeMap S ρ
        (I.symToRees U (algebraMap _ _ a)) = _
      rw [I.symToRees_algebraMap]
      simp only [TauCeti.GradedAlgebra.baseChangeMap_apply]
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm) with hf
  show Function.Bijective f
  obtain ⟨φ, hφ⟩ := hU
  set M := Γ(I.toModules, U) with hM
  set e := I.toModulesSectionsEquiv U with he
  -- A-linear identification of the base-changed sections with the conormal module.
  set cJ := TensorProduct.quotTensorEquivQuotSMul (↥J) J with hcJ
  set cM := TensorProduct.congr (LinearEquiv.refl A S) e with hcM
  set cA := cM.trans cJ with hcA
  have hSlin : ∀ (s : S) (y : S ⊗[A] M), cA (s • y) = s • (cA y) := by
    intro s y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    have e1 : (Ideal.Quotient.mk J) a • y = a • y :=
      IsScalarTower.algebraMap_smul S a y
    have e2 : (Ideal.Quotient.mk J) a • (cA y) = a • (cA y) :=
      IsScalarTower.algebraMap_smul S a (cA y)
    rw [e1, e2, map_smul]
  -- The S-linear identification of base-changed sections with the conormal module.
  set β : S ⊗[A] M ≃ₗ[S] J.Cotangent :=
    { toFun := cA, invFun := cA.symm, map_add' := map_add cA,
      map_smul' := fun s y => hSlin s y, left_inv := cA.left_inv,
      right_inv := cA.right_inv } with hβdef
  have hβ : ∀ (s : S) (m : M), β (s ⊗ₜ[A] m) = s • (J.toCotangent (e m)) := by
    intro s m
    have h1m : β (1 ⊗ₜ[A] m) = J.toCotangent (e m) := by
      show cA (1 ⊗ₜ[A] m) = J.toCotangent (e m)
      simp only [hcA, hcM, hcJ, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply]
      rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
      rfl
    have h2 : (s ⊗ₜ[A] m) = s • (1 ⊗ₜ[A] m) := by
      rw [TensorProduct.smul_tmul']
      simp
    calc β (s ⊗ₜ[A] m) = β (s • (1 ⊗ₜ[A] m)) := by rw [h2]
      _ = s • (β (1 ⊗ₜ[A] m)) := by
          show cA (s • (1 ⊗ₜ[A] m)) = s • (cA (1 ⊗ₜ[A] m))
          rw [hSlin]
      _ = s • (J.toCotangent (e m)) := by rw [h1m]
  -- Scalar-extension and symmetric algebra identifications.
  set stAlg : S ⊗[A] SymmetricAlgebra A M ≃ₐ[S] SymmetricAlgebra S (S ⊗[A] M) :=
    (SymmetricAlgebra.scalarTensorBialgEquiv (k := A) (K := S) (M := M)).toAlgEquiv with hst
  set symβ : SymmetricAlgebra S (S ⊗[A] M) ≃ₐ[S] SymmetricAlgebra S J.Cotangent :=
    SymmetricAlgebra.mapEquiv S β with hsymβ
  set Θ : S ⊗[A] SymmetricAlgebra A M ≃ₐ[S] S ⊗[A] reesAlgebra J :=
    stAlg.trans (symβ.trans φ) with hΘ
  -- The graded map as an S-algebra map.
  set fAlg : S ⊗[A] SymmetricAlgebra A M →ₐ[S] S ⊗[A] reesAlgebra J :=
    { toRingHom := f.toRingHom,
      commutes' := fun s => by
        simp [hf, TauCeti.GradedAlgebra.baseChangeLift_tmul, Algebra.smul_def]
        rfl } with hfAlg
  -- Agreement on the generating pure tensors.
  have key : ∀ (s : S) (m : M),
      Θ (s ⊗ₜ[A] (SymmetricAlgebra.ι A M m)) =
        f (s ⊗ₜ[A] (SymmetricAlgebra.ι A M m)) := by
    intro s m
    simp only [hΘ, hst, hsymβ, AlgEquiv.trans_apply, BialgEquiv.coe_toAlgEquiv,
      SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι, SymmetricAlgebra.mapEquiv_ι, hβ,
      map_smul]
    erw [hφ]
    simp only [hf, hf₀, TauCeti.GradedAlgebra.baseChangeLift_tmul, GradedRingHom.comp_apply,
      TauCeti.GradedAlgebra.baseChangeMap_apply]
    erw [I.symToRees_ι]
    rfl
  -- The comparison is the graded map, via the symmetric algebra.
  set Θ' := Θ.toAlgHom.comp stAlg.symm.toAlgHom with hΘ'
  set f' := fAlg.comp stAlg.symm.toAlgHom with hf'
  have hAlg : Θ' = f' := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add y z hy hz =>
      simp [map_add, hy, hz]
    | tmul s m =>
      simp [hΘ', hf']
      erw [SymmetricAlgebra.scalarTensorBialgEquiv_symm_ι_tmul]
      exact key s m
  have hΘf : Θ.toAlgHom = fAlg := by
    apply AlgHom.ext
    intro w
    have h := AlgHom.congr_fun hAlg (stAlg w)
    simp [hΘ', hf'] at h
    exact h
  have hring : Θ.toRingHom = f.toRingHom := congrArg AlgHom.toRingHom hΘf
  have hfun : ⇑f = ⇑Θ := (congrArg DFunLike.coe hring).symm
  exact hfun ▸ Θ.bijective

end
