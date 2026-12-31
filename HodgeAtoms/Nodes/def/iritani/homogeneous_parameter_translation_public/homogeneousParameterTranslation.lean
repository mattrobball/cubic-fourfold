module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.AlgebraicGeometry.ProjectiveSpace.LinearSubst
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation

@[expose] public section

namespace HodgeAtoms

open MvPolynomial

set_option quotPrecheck false

local notation "P[" R "]" => MvPolynomial Bool R
local notation "denominators[" R "]" =>
  Submonoid.closure {p : P[R] | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}


/-- The integral shear `λ ↦ λ - b z`, `z ↦ z` extends to the homogeneous localization. -/
@[blueprint "homogeneous_parameter_translation"]
noncomputable def homogeneousParameterTranslation (R : Type*) [CommRing R] (b : ℤ) :
    HomogeneousParameterLocalization R ≃+* HomogeneousParameterLocalization R := by
  let rename : MvPolynomial Bool R ≃ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.renameEquiv R finTwoEquiv.symm
  let shear : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
    AlgebraicGeometry.ProjectiveSpace.shearEquiv R (by decide : (0 : Fin 2) ≠ 1) (-(b : R))
  let eAlg : P[R] ≃ₐ[R] P[R] := rename.trans (shear.trans rename.symm)
  let e : P[R] ≃+* P[R] := eAlg.toRingEquiv
  have preserves (f : P[R] ≃ₐ[R] P[R]) {p : P[R]} {n : ℕ}
      (h : p.IsHomogeneous n) (hvar : ∀ i, (f (X i)).IsHomogeneous 1) :
      (f p).IsHomogeneous n := by
    have hf : f.toAlgHom = MvPolynomial.aeval (fun i => f (X i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    change (f.toAlgHom p).IsHomogeneous n
    rw [hf]
    change (eval₂ C (fun i => f (X i)) p).IsHomogeneous n
    simpa only [MvPolynomial.aeval_eq_eval₂Hom, coe_eval₂Hom, one_mul] using
      h.eval₂ C (fun i => f (X i)) (isHomogeneous_C Bool) hvar
  have hvar (i : Bool) : (e (X i)).IsHomogeneous 1 := by
    cases i
    · simp [e, eAlg, rename, shear, finTwoEquiv,
        AlgebraicGeometry.ProjectiveSpace.shearEquiv_apply,
        AlgebraicGeometry.ProjectiveSpace.shearAlgHom_X_of_ne,
        isHomogeneous_X]
    · simpa [e, eAlg, rename, shear, finTwoEquiv,
        AlgebraicGeometry.ProjectiveSpace.shearEquiv_apply,
        AlgebraicGeometry.ProjectiveSpace.shearAlgHom_X_self,
        AlgebraicGeometry.ProjectiveSpace.shearAlgHom_X_of_ne,
        sub_eq_add_neg, mul_assoc] using
        (isHomogeneous_X R true).sub (isHomogeneous_C_mul_X (b : R) false)
  have hvarSymm (i : Bool) : (eAlg.symm (X i)).IsHomogeneous 1 := by
    cases i
    · simp [eAlg, rename, finTwoEquiv, shear,
        AlgebraicGeometry.ProjectiveSpace.shearEquiv_symm_apply,
        AlgebraicGeometry.ProjectiveSpace.shearAlgHom_X_of_ne,
        isHomogeneous_X]
    · simpa [eAlg, rename, finTwoEquiv, shear,
        AlgebraicGeometry.ProjectiveSpace.shearEquiv_symm_apply,
        AlgebraicGeometry.ProjectiveSpace.shearAlgHom_X_self,
        AlgebraicGeometry.ProjectiveSpace.shearAlgHom_X_of_ne] using
        (isHomogeneous_X R true).add (isHomogeneous_C_mul_X (b : R) false)
  have hden : denominators[R].map e.toMonoidHom = denominators[R] := by
    rw [MonoidHom.map_mclosure]
    congr 1
    ext p
    constructor
    · rintro ⟨q, ⟨hq, n, hn⟩, rfl⟩
      exact ⟨fun heq => hq (e.injective (heq.trans e.map_zero.symm)),
        n, preserves eAlg hn hvar⟩
    · rintro ⟨hp, n, hn⟩
      have hpre : e.symm p ≠ 0 := by
        intro heq
        apply hp
        apply e.symm.injective
        simpa using heq
      exact ⟨e.symm p, ⟨hpre, n, preserves eAlg.symm hn hvarSymm⟩,
        e.apply_symm_apply p⟩
  exact IsLocalization.ringEquivOfRingEquiv _ _ e hden

end HodgeAtoms
