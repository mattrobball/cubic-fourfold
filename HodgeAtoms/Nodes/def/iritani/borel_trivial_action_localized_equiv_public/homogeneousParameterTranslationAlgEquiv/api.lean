module

public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
import all HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv

public noncomputable section

open MvPolynomial

namespace HodgeAtoms

/-- `homogeneousParameterTranslationAlgEquiv` acts on the underlying localized ring as
`homogeneousParameterTranslation`, shifting `λ ↦ λ - b z`, fixing `z`, and forming a group action
in `b : ℤ`. -/
theorem homogeneousParameterTranslationAlgEquiv_apply (R : Type*) [CommRing R] (b : ℤ) :
    (∀ x, homogeneousParameterTranslationAlgEquiv R b x = homogeneousParameterTranslation R b x) ∧
    (homogeneousParameterTranslationAlgEquiv R b
        (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (X true)) =
      algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R)
        (X true - C (b : R) * X false)) ∧
    (homogeneousParameterTranslationAlgEquiv R b
        (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (X false)) =
      algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (X false)) ∧
    (∀ x, homogeneousParameterTranslationAlgEquiv R 0 x = x) ∧
    (∀ a x, homogeneousParameterTranslationAlgEquiv R a
        (homogeneousParameterTranslationAlgEquiv R b x) =
      homogeneousParameterTranslationAlgEquiv R (a + b) x) := by
  have hval : ∀ c x, homogeneousParameterTranslationAlgEquiv R c x =
      homogeneousParameterTranslation R c x := fun _ _ => rfl
  have hXtrue : ∀ c : ℤ,
      homogeneousParameterTranslation R c
          (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (X true)) =
        algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R)
          (X true - C (c : R) * X false) := by
    intro c
    unfold homogeneousParameterTranslation
    dsimp only
    rw [IsLocalization.ringEquivOfRingEquiv_eq]
    congr 1
    simp [finTwoEquiv, AlgebraicGeometry.ProjectiveSpace.shearEquiv_apply,
      AlgebraicGeometry.ProjectiveSpace.shearAlgHom_X_self, sub_eq_add_neg]
  have hXfalse : ∀ c : ℤ,
      homogeneousParameterTranslation R c
          (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (X false)) =
        algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (X false) := by
    intro c
    unfold homogeneousParameterTranslation
    dsimp only
    rw [IsLocalization.ringEquivOfRingEquiv_eq]
    congr 1
    simp [finTwoEquiv, AlgebraicGeometry.ProjectiveSpace.shearEquiv_apply,
      AlgebraicGeometry.ProjectiveSpace.shearAlgHom_X_of_ne]
  have h0 : ∀ x, homogeneousParameterTranslationAlgEquiv R 0 x = x := by
    let D := Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
    have hHom : (homogeneousParameterTranslationAlgEquiv R 0).toRingHom = RingHom.id _ := by
      apply IsLocalization.ringHom_ext D
      apply MvPolynomial.ringHom_ext
      · intro r
        change homogeneousParameterTranslationAlgEquiv R 0
            (algebraMap R (HomogeneousParameterLocalization R) r) =
          algebraMap R (HomogeneousParameterLocalization R) r
        exact AlgEquiv.commutes _ r
      · intro i
        cases i
        · simpa [hval] using hXfalse 0
        · simpa [hval] using hXtrue 0
    intro x
    exact RingHom.congr_fun hHom x
  have hcomp : ∀ a x, homogeneousParameterTranslationAlgEquiv R a
        (homogeneousParameterTranslationAlgEquiv R b x) =
      homogeneousParameterTranslationAlgEquiv R (a + b) x := by
    intro a
    let D := Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
    have hHom : ((homogeneousParameterTranslationAlgEquiv R a).toRingHom.comp
        (homogeneousParameterTranslationAlgEquiv R b).toRingHom) =
        (homogeneousParameterTranslationAlgEquiv R (a + b)).toRingHom := by
      apply IsLocalization.ringHom_ext D
      apply MvPolynomial.ringHom_ext
      · intro r
        change homogeneousParameterTranslationAlgEquiv R a
            (homogeneousParameterTranslationAlgEquiv R b
              (algebraMap R (HomogeneousParameterLocalization R) r)) =
          homogeneousParameterTranslationAlgEquiv R (a + b)
            (algebraMap R (HomogeneousParameterLocalization R) r)
        simp [AlgEquiv.commutes]
      · intro i
        cases i
        · change homogeneousParameterTranslation R a
              (homogeneousParameterTranslation R b
                (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (X false))) =
            homogeneousParameterTranslation R (a + b)
              (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (X false))
          rw [hXfalse b, hXfalse a, hXfalse (a + b)]
        · change homogeneousParameterTranslation R a
              (homogeneousParameterTranslation R b
                (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (X true))) =
            homogeneousParameterTranslation R (a + b)
              (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (X true))
          rw [hXtrue b, map_sub, map_mul, map_sub, map_mul, hXtrue a, hXfalse a, hXtrue (a + b)]
          have hC : homogeneousParameterTranslation R a
              (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (C (b : R))) =
              algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (C (b : R)) := by
            exact (homogeneousParameterTranslationAlgEquiv R a).commutes (b : R)
          rw [hC, ← map_mul, ← map_sub]
          congr 1
          push_cast
          rw [map_add]
          ring
    intro x
    exact RingHom.congr_fun hHom x
  exact ⟨hval b, hXtrue b, hXfalse b, h0, hcomp⟩

end HodgeAtoms
