module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation

public noncomputable section

namespace HodgeAtoms

open MvPolynomial

set_option quotPrecheck false in
local notation "denominators[" R "]" =>
  Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}

/-- Substitution of `-z` for `z` on the homogeneous rational parameter ring,
fixing `λ` and the coefficient ring. The involution is extended from the
polynomial ring because it preserves the homogeneous denominators. -/
@[blueprint "homogeneous_parameter_negate_z"]
def homogeneousParameterNegateZ (R : Type*) [CommRing R] :
    HomogeneousParameterLocalization R ≃ₐ[R] HomogeneousParameterLocalization R := by
  let P := MvPolynomial Bool R
  let σ : P →ₐ[R] P := MvPolynomial.aeval fun i => if i then X i else -X i
  have hfalse : σ (X false) = -X false := MvPolynomial.aeval_X _ _
  have htrue : σ (X true) = X true := MvPolynomial.aeval_X _ _
  have hσ : σ.comp σ = AlgHom.id R P := by
    apply MvPolynomial.algHom_ext
    intro i
    change σ (σ (X i)) = X i
    cases i <;> simp only [hfalse, htrue, map_neg, neg_neg]
  let e := AlgEquiv.ofAlgHom σ σ hσ hσ
  have hdeg {p : P} {n : ℕ} (h : p.IsHomogeneous n) : (σ p).IsHomogeneous n := by
    change (eval₂ C (fun i : Bool => if i then X i else -X i) p).IsHomogeneous n
    refine (one_mul n) ▸ h.eval₂ C _ (isHomogeneous_C Bool) ?_
    intro i
    cases i
    · exact (isHomogeneous_X R false).neg
    · exact isHomogeneous_X R true
  have hden : denominators[R].map e.toRingEquiv.toMonoidHom = denominators[R] := by
    rw [MonoidHom.map_mclosure]
    congr 1
    ext p
    constructor
    · rintro ⟨q, ⟨hq, n, hn⟩, rfl⟩
      exact ⟨fun h => hq (e.injective (h.trans e.map_zero.symm)), n, hdeg hn⟩
    · rintro ⟨hp, n, hn⟩
      refine ⟨e.symm p, ⟨?_, n, hdeg hn⟩, e.apply_symm_apply p⟩
      intro h
      apply hp
      rw [← e.apply_symm_apply p, h, map_zero]
  refine AlgEquiv.ofCommutes (IsLocalization.ringEquivOfRingEquiv _ _ e.toRingEquiv hden) ?_
  intro r
  change IsLocalization.ringEquivOfRingEquiv _ _ e.toRingEquiv hden
    (algebraMap P (HomogeneousParameterLocalization R) (C r)) =
      algebraMap P (HomogeneousParameterLocalization R) (C r)
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  exact congrArg (algebraMap P (HomogeneousParameterLocalization R)) (σ.commutes r)

/-- On polynomials, the localized automorphism acts by ordinary substitution. -/
theorem homogeneousParameterNegateZ_algebraMap (R : Type*) [CommRing R]
    (p : MvPolynomial Bool R) :
    homogeneousParameterNegateZ R
      (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) p) =
    algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R)
      (MvPolynomial.aeval (fun i : Bool => if i then X i else -X i) p) := by
  let L := HomogeneousParameterLocalization R
  have apply_ofCommutes (e : L ≃+* L)
      (h : ∀ r : R, e (algebraMap R L r) = algebraMap R L r) (x : L) :
      AlgEquiv.ofCommutes e h x = e x := rfl
  unfold homogeneousParameterNegateZ
  dsimp only
  rw [apply_ofCommutes, IsLocalization.ringEquivOfRingEquiv_eq]
  rfl

end HodgeAtoms
