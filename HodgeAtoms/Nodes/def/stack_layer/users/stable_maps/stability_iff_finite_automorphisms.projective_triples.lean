module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Intersection.Projections.DualClosedPoints
public import StacksFrontier.AlgebraicGeometry.Intersection.Projections.LinearAction
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.RelativeLinearAction
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLine
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.MatrixTwoTransitive
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineProjModel
import TauCeti.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.LinearAlgebra.Projectivization.MultipleTransitivity

/-!
# Triple transitivity on the projective line

Step of `def.stack_layer.users.stable_maps.stability_iff_finite_automorphisms`
(assessment #392, converse direction): any three distinct closed points of the projective
line over an algebraically closed field can be carried to any other three by an automorphism
of the line over the field. Banked here as a standalone geometric step; the gluing across
nodes for the converse is a later step.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

noncomputable section

universe u

/-- Transport of the `≃ₗ`-action on a projectivization along `mapEquiv`. -/
theorem mapEquiv_smul_conj {K V W : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (φ : V ≃ₗ[K] W) (h : W ≃ₗ[K] W)
    (p : Projectivization K V) :
    Stacks.Projectivization.mapEquiv φ ((φ.trans (h.trans φ.symm)) • p) =
      h • Stacks.Projectivization.mapEquiv φ p := by
  induction p using Projectivization.ind with | h v hv =>
  simp [Stacks.Projectivization.mapEquiv, Projectivization.smul_mk, Projectivization.map_mk,
    LinearEquiv.smul_def]

/-- The matrix action on `ℙ K (Fin 2 → K)` is the linear-equivalence action of `toLin`. -/
theorem matrix_smul_eq_toLin_smul {K : Type u} [Field K]
    (M : Matrix.GeneralLinearGroup (Fin 2) K) (p : Projectivization K (Fin 2 → K)) :
    M • p = (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv • p := by
  induction p using Projectivization.ind with | h v hv =>
  rw [Projectivization.smul_mk, Projectivization.smul_mk]
  congr 1

/-- **Triple transitivity on the closed points of `𝐏(Fin 2 → K)`**, as a statement about
`map`: the general linear group carries any ordered triple of distinct closed points to any
other. -/
theorem exists_map_apply_eq_apply_eq_apply_eq {K : Type u} [Field K] [IsAlgClosed K]
    (a b c a' b' c' : Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.ClosedPoints K (Fin 2 → K))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ g : LinearMap.GeneralLinearGroup K (Fin 2 → K),
      Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.map K (Fin 2 → K) g a.val = a'.val ∧
        Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.map K (Fin 2 → K) g b.val = b'.val ∧
        Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.map K (Fin 2 → K) g c.val = c'.val := by
  classical
  set E := Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.closedPointsEquivDual K (Fin 2 → K) with hE
  set φ := (Pi.basisFun K (Fin 2)).toDualEquiv.symm with hφ
  have hEapp (p : Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.ClosedPoints K (Fin 2 → K)) :
      Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.closedPointOfDual K (Fin 2 → K) (E.symm p) = p :=
    E.apply_symm_apply p
  have hne : ∀ {x y : Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.ClosedPoints K (Fin 2 → K)}, x ≠ y →
      Stacks.Projectivization.mapEquiv φ (E.symm x) ≠ Stacks.Projectivization.mapEquiv φ (E.symm y) :=
    fun hxy h => hxy (E.symm.injective ((Stacks.Projectivization.mapEquiv φ).injective h))
  obtain ⟨M, hM₁, hM₂, hM₃⟩ :=
    (MulAction.is_three_pretransitive_iff.mp
      (Projectivization.instIsMultiplyPretransitiveGLThree (K := K)))
      (hne hab) (hne hac) (hne hbc) (hne hab') (hne hac') (hne hbc')
  have step : ∀ {x y : Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.ClosedPoints K (Fin 2 → K)},
      M • Stacks.Projectivization.mapEquiv φ (E.symm x) =
          Stacks.Projectivization.mapEquiv φ (E.symm y) →
        (φ.trans (((Matrix.GeneralLinearGroup.toLin M).toLinearEquiv).trans φ.symm)) •
          E.symm x = E.symm y := by
    intro x y hxy
    apply (Stacks.Projectivization.mapEquiv φ).injective
    rw [mapEquiv_smul_conj, ← matrix_smul_eq_toLin_smul]
    exact hxy
  obtain ⟨L, hL⟩ := Stacks.LinearEquiv.exists_dualMap_eq
    (φ.trans (((Matrix.GeneralLinearGroup.toLin M).toLinearEquiv).trans φ.symm))
  have key : ∀ x y : Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.ClosedPoints K (Fin 2 → K),
      (φ.trans (((Matrix.GeneralLinearGroup.toLin M).toLinearEquiv).trans φ.symm)) •
          E.symm x = E.symm y →
        Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.map K (Fin 2 → K)
          (LinearMap.GeneralLinearGroup.ofLinearEquiv L) x.val = y.val := by
    intro x y hxy
    have h := Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.closedPointOfDual_dualMap_smul K (Fin 2 → K) L (E.symm x)
    rw [hL, hxy, hEapp, hEapp] at h
    exact h.symm
  exact ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv L, key a a' (step hM₁),
    key b b' (step hM₂), key c c' (step hM₃)⟩

/-- **Triple transitivity of the matrix action on `ℙ¹_K` on closed points.** -/
theorem exists_matrixToAut_apply_eq_apply_eq_apply_eq {K : Type u} [Field K] [IsAlgClosed K]
    (a b c a' b' c' : Stacks.AlgebraicGeometry.projectiveSpaceOverRing 1 (.of K))
    (ha : IsClosed ({a} : Set _)) (hb : IsClosed ({b} : Set _)) (hc : IsClosed ({c} : Set _))
    (ha' : IsClosed ({a'} : Set _)) (hb' : IsClosed ({b'} : Set _))
    (hc' : IsClosed ({c'} : Set _))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ M : Matrix.GeneralLinearGroup (Fin (1 + 1)) K,
      (Stacks.AlgebraicGeometry.projectiveSpaceMatrixToAut K 1 M).asIso.hom a = a' ∧
        (Stacks.AlgebraicGeometry.projectiveSpaceMatrixToAut K 1 M).asIso.hom b = b' ∧
        (Stacks.AlgebraicGeometry.projectiveSpaceMatrixToAut K 1 M).asIso.hom c = c' := by
  have key : ∀ {p q : Stacks.AlgebraicGeometry.projectiveSpaceOverRing 1 (.of K)}
      (g : LinearMap.GeneralLinearGroup K (Fin 2 → K)),
      Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.map K (Fin 2 → K) g
        ((Stacks.AlgebraicGeometry.projectiveSpaceOfModuleIso (Pi.basisFun K (Fin 2))).inv p) =
          (Stacks.AlgebraicGeometry.projectiveSpaceOfModuleIso (Pi.basisFun K (Fin 2))).inv q →
        (Stacks.AlgebraicGeometry.projectiveSpaceMatrixToAut K 1
          (Matrix.GeneralLinearGroup.toLin.symm g⁻¹)).asIso.hom p = q := by
    intro p q g h
    rw [Stacks.AlgebraicGeometry.projectiveSpaceMatrixToAut_hom_apply, MulEquiv.apply_symm_apply, inv_inv, h]
    exact Stacks.AlgebraicGeometry.projectiveSpaceOfModuleIso_hom_inv_apply K 1 q
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_map_apply_eq_apply_eq_apply_eq
    ⟨_, Stacks.AlgebraicGeometry.isClosed_singleton_projectiveSpaceOfModuleIso_inv K 1 ha⟩
    ⟨_, Stacks.AlgebraicGeometry.isClosed_singleton_projectiveSpaceOfModuleIso_inv K 1 hb⟩
    ⟨_, Stacks.AlgebraicGeometry.isClosed_singleton_projectiveSpaceOfModuleIso_inv K 1 hc⟩
    ⟨_, Stacks.AlgebraicGeometry.isClosed_singleton_projectiveSpaceOfModuleIso_inv K 1 ha'⟩
    ⟨_, Stacks.AlgebraicGeometry.isClosed_singleton_projectiveSpaceOfModuleIso_inv K 1 hb'⟩
    ⟨_, Stacks.AlgebraicGeometry.isClosed_singleton_projectiveSpaceOfModuleIso_inv K 1 hc'⟩
    (fun h => hab (Stacks.AlgebraicGeometry.projectiveSpaceOfModuleIso_inv_injective K 1 (congrArg Subtype.val h)))
    (fun h => hac (Stacks.AlgebraicGeometry.projectiveSpaceOfModuleIso_inv_injective K 1 (congrArg Subtype.val h)))
    (fun h => hbc (Stacks.AlgebraicGeometry.projectiveSpaceOfModuleIso_inv_injective K 1 (congrArg Subtype.val h)))
    (fun h => hab' (Stacks.AlgebraicGeometry.projectiveSpaceOfModuleIso_inv_injective K 1 (congrArg Subtype.val h)))
    (fun h => hac' (Stacks.AlgebraicGeometry.projectiveSpaceOfModuleIso_inv_injective K 1 (congrArg Subtype.val h)))
    (fun h => hbc' (Stacks.AlgebraicGeometry.projectiveSpaceOfModuleIso_inv_injective K 1 (congrArg Subtype.val h)))
  exact ⟨_, key g hg₁, key g hg₂, key g hg₃⟩

/-- **Any three distinct closed points of `ℙ¹_K` can be carried to any other three by an
isomorphism over `K`.** -/
theorem exists_projectiveLineIso_apply_eq {K : Type u} [Field K] [IsAlgClosed K]
    (a b c a' b' c' : Stacks.AlgebraicGeometry.projectiveLine K)
    (ha : IsClosed ({a} : Set _)) (hb : IsClosed ({b} : Set _)) (hc : IsClosed ({c} : Set _))
    (ha' : IsClosed ({a'} : Set _)) (hb' : IsClosed ({b'} : Set _))
    (hc' : IsClosed ({c'} : Set _))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ σ : Stacks.AlgebraicGeometry.projectiveLine K ≅ Stacks.AlgebraicGeometry.projectiveLine K,
      σ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
          Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
        σ.hom a = a' ∧ σ.hom b = b' ∧ σ.hom c = c' := by
  set τ := Stacks.AlgebraicGeometry.projectiveLineIsoProjectiveSpaceOver K with hτ
  have hclosed : ∀ {x : Stacks.AlgebraicGeometry.projectiveLine K},
      IsClosed ({x} : Set _) → IsClosed ({τ.hom x} : Set _) := by
    intro x hx
    have h := (Scheme.homeoOfIso τ).isClosedMap _ hx
    rwa [Set.image_singleton] at h
  have hne : ∀ {x y : Stacks.AlgebraicGeometry.projectiveLine K}, x ≠ y → τ.hom x ≠ τ.hom y :=
    fun hxy h => hxy ((Scheme.homeoOfIso τ).injective h)
  have hinv_hom : ∀ x : Stacks.AlgebraicGeometry.projectiveLine K, τ.inv (τ.hom x) = x :=
    fun x => (Scheme.homeoOfIso τ).symm_apply_apply x
  obtain ⟨M, hM₁, hM₂, hM₃⟩ := exists_matrixToAut_apply_eq_apply_eq_apply_eq
    (τ.hom a) (τ.hom b) (τ.hom c) (τ.hom a') (τ.hom b') (τ.hom c')
    (hclosed ha) (hclosed hb) (hclosed hc) (hclosed ha') (hclosed hb') (hclosed hc')
    (hne hab) (hne hac) (hne hbc) (hne hab') (hne hac') (hne hbc')
  refine ⟨τ ≪≫ (Stacks.AlgebraicGeometry.projectiveSpaceMatrixToAut K 1 M).asIso ≪≫ τ.symm, ?_, ?_, ?_, ?_⟩
  · have hoverτ : τ.hom ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOverRing 1 (.of K) ↘ Spec (.of K)) =
        Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) :=
      Stacks.AlgebraicGeometry.projectiveLineIsoProjectiveSpaceOver_hom_fst K
    have hoverinv : τ.inv ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
        Stacks.AlgebraicGeometry.projectiveSpaceOverRing 1 (.of K) ↘ Spec (.of K) :=
      τ.inv_comp_eq.2 hoverτ.symm
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [hoverinv,
      Stacks.AlgebraicGeometry.projectiveSpaceMatrixToAut_hom_comp_structureMorphism]
    exact hoverτ
  · show τ.inv ((Stacks.AlgebraicGeometry.projectiveSpaceMatrixToAut K 1 M).asIso.hom (τ.hom a)) = a'
    rw [hM₁]
    exact hinv_hom a'
  · show τ.inv ((Stacks.AlgebraicGeometry.projectiveSpaceMatrixToAut K 1 M).asIso.hom (τ.hom b)) = b'
    rw [hM₂]
    exact hinv_hom b'
  · show τ.inv ((Stacks.AlgebraicGeometry.projectiveSpaceMatrixToAut K 1 M).asIso.hom (τ.hom c)) = c'
    rw [hM₃]
    exact hinv_hom c'

end

end HodgeAtoms.Stack
