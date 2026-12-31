module

public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
import all HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api

public noncomputable section

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

/-- Evaluation and group-action formulas for `trivialActionLocalizedHom`,
`trivialActionLocalizedEquiv`, and `localizedBorelTranslate`. Translation by shift zero is the
identity on every element, which is stronger than, and stated separately from, preservation of
the zero element at every shift. -/
theorem trivialActionLocalizedHom_spec (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    (∀ (s : HomogeneousParameterLocalization ℂ) (a : OrdinaryCohomologyRing F ℂ),
      trivialActionLocalizedHom F htriv (s ⊗ₜ[ℂ] a) =
        s ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (ordinaryToBorelCohomology F htriv a)) ∧
    (∀ x, trivialActionLocalizedEquiv F htriv x = trivialActionLocalizedHom F htriv x) ∧
    (∀ (b : ℤ) (s : HomogeneousParameterLocalization ℂ) (a : OrdinaryCohomologyRing F ℂ),
      localizedBorelTranslate F htriv b (trivialActionLocalizedEquiv F htriv (s ⊗ₜ[ℂ] a)) =
        trivialActionLocalizedEquiv F htriv
          (homogeneousParameterTranslationAlgEquiv ℂ b s ⊗ₜ[ℂ] a)) ∧
    (∀ x, localizedBorelTranslate F htriv 0 x = x) ∧
    (∀ (a b : ℤ) x,
      localizedBorelTranslate F htriv a (localizedBorelTranslate F htriv b x) =
        localizedBorelTranslate F htriv (a + b) x) ∧
    (∀ (b : ℤ) (s : HomogeneousParameterLocalization ℂ),
      localizedBorelTranslate F htriv b
          (algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ) s) =
        algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (homogeneousParameterTranslationAlgEquiv ℂ b s)) ∧
    (∀ b : ℤ, localizedBorelTranslate F htriv b 0 = 0) := by
  have hhom : ∀ (s : HomogeneousParameterLocalization ℂ) (a : OrdinaryCohomologyRing F ℂ),
      trivialActionLocalizedHom F htriv (s ⊗ₜ[ℂ] a) =
        s ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (ordinaryToBorelCohomology F htriv a) := by
    intro s a
    unfold trivialActionLocalizedHom
    rw [Algebra.TensorProduct.lift_tmul]
    change (s ⊗ₜ[MvPolynomial Bool ℂ] (1 : BorelLoopCohomologyRing F ℂ)) *
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          Polynomial.C (ordinaryToBorelCohomology F htriv a)) = _
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have heq : ∀ x, trivialActionLocalizedEquiv F htriv x = trivialActionLocalizedHom F htriv x :=
    fun _ => rfl
  have htrans : ∀ (b : ℤ) (s : HomogeneousParameterLocalization ℂ) (a : OrdinaryCohomologyRing F ℂ),
      localizedBorelTranslate F htriv b (trivialActionLocalizedEquiv F htriv (s ⊗ₜ[ℂ] a)) =
        trivialActionLocalizedEquiv F htriv
          (homogeneousParameterTranslationAlgEquiv ℂ b s ⊗ₜ[ℂ] a) := by
    intro b s a
    unfold localizedBorelTranslate
    simp
  have h0 : ∀ x, localizedBorelTranslate F htriv 0 x = x := by
    intro x
    obtain ⟨y, rfl⟩ := (trivialActionLocalizedEquiv F htriv).surjective x
    induction y using TensorProduct.inductionOn with
    | tmul s a =>
      rw [htrans 0 s a, (homogeneousParameterTranslationAlgEquiv_apply ℂ 0).2.2.2.1 s]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  have hadd : ∀ (a b : ℤ) x,
      localizedBorelTranslate F htriv a (localizedBorelTranslate F htriv b x) =
        localizedBorelTranslate F htriv (a + b) x := by
    intro a b x
    obtain ⟨y, rfl⟩ := (trivialActionLocalizedEquiv F htriv).surjective x
    induction y using TensorProduct.inductionOn with
    | tmul s u =>
      rw [htrans b s u, htrans a _ u, htrans (a + b) s u,
        (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.2.2.2 a s]
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  have halg : ∀ (b : ℤ) (s : HomogeneousParameterLocalization ℂ),
      localizedBorelTranslate F htriv b
          (algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ) s) =
        algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (homogeneousParameterTranslationAlgEquiv ℂ b s) := by
    intro b s
    have hs : algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ) s =
        trivialActionLocalizedEquiv F htriv (s ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) := by
      rw [heq, hhom, map_one, map_one]
      rfl
    have hs' : algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (homogeneousParameterTranslationAlgEquiv ℂ b s) =
        trivialActionLocalizedEquiv F htriv
          (homogeneousParameterTranslationAlgEquiv ℂ b s ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) := by
      rw [heq, hhom, map_one, map_one]
      rfl
    rw [hs, htrans, ← hs']
  have hzero : ∀ b : ℤ, localizedBorelTranslate F htriv b 0 = 0 :=
    fun b => map_zero (localizedBorelTranslate F htriv b)
  exact ⟨hhom, heq, htrans, h0, hadd, halg, hzero⟩

end HodgeAtoms
