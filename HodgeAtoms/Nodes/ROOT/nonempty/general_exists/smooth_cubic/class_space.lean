module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficients
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.middle_lattice.real_signature.finrank_rational
import SymplecticGeometry.Geometry.Manifold.DeRham.SmoothFamily.GoodCover
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients

public section

open AlgebraicGeometry CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms.SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The pairing of closed real four-forms is bilinear. -/
theorem exists_pairing_bilinear :
    ∃ B : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4 →ₗ[ℝ]
        TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4 →ₗ[ℝ] ℝ,
      ∀ b b', B b b' = F.pairing b b' := by
  have h (b b') : F.pairing b b' = SmoothForm.integralTopFormₗ F.orientation
      (SmoothForm.wedge b.1 b'.1) := by
    rw [F.pairing_def, SmoothForm.integralTopFormₗ_apply]
  refine ⟨LinearMap.mk₂ ℝ F.pairing ?_ ?_ ?_ ?_, fun b b' => rfl⟩
  · intro b b' c
    simp only [h, SmoothForm.wedge_def, Submodule.coe_add, map_add, LinearMap.add_apply]
  · intro r b c
    simp only [h, SmoothForm.wedge_def, Submodule.coe_smul, map_smul, LinearMap.smul_apply]
  · intro b c c'
    simp only [h, SmoothForm.wedge_def, Submodule.coe_add, map_add]
  · intro r b c
    simp only [h, SmoothForm.wedge_def, Submodule.coe_smul, map_smul]

/-- The complex class of a closed real four-form is the complex image of its real class. -/
theorem complexClass_eq_coefficientMap (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    F.complexClass b =
      coefficientMap (algebraMap ℝ ℂ) (TopCat.of F.Points) 4 (F.realClass 4 b) :=
  (F.complexClass_def b).trans (F.coefficientMap_realClass 4 b).symm

/-- The complex class is additive. -/
theorem complexClass_add (b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    F.complexClass (b + b') = F.complexClass b + F.complexClass b' := by
  rw [F.complexClass_def, F.complexClass_def, F.complexClass_def, TauCeti.closedForms.ofReal_add]
  exact map_add ((deRhamClass (E := Fin 4 → ℂ) F.Points).1 4) _ _

/-- The complex class is compatible with real multiples. -/
theorem complexClass_smul (r : ℝ) (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    F.complexClass (r • b) = (r : ℂ) • F.complexClass b := by
  rw [F.complexClass_def, F.complexClass_def, TauCeti.closedForms.ofReal_smul]
  exact map_smul ((deRhamClass (E := Fin 4 → ℂ) F.Points).1 4) _ _

/-- **A finite-dimensional space of closed forms that represents all classes.** There are a natural
number `n` and a linear map from `ℝⁿ` to the closed real four-forms on a smooth cubic fourfold such
that each class of a closed form is the class of the image of exactly one vector. The vectors whose
class is the real image of a rational class are countable in number. -/
@[blueprint "nl_class_space"]
theorem exists_class_space :
    ∃ (n : ℕ) (β : (Fin n → ℝ) →ₗ[ℝ] TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4),
      (∀ b, ∃! v, F.realClass 4 (β v) = F.realClass 4 b) ∧
      {v | ∃ u, coefficientMap (algebraMap ℚ ℝ) (TopCat.of F.Points) 4 u =
        F.realClass 4 (β v)}.Countable := by
  have : FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :=
    SymplecticGeometry.finiteDimensional_deRhamCohomology
  obtain ⟨s, hs⟩ := (deRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) (M := F.Points) 4).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (deRhamCohomology.mk_surjective 𝓘(ℝ, Fin 4 → ℂ) 4))
  let e := (Module.finBasis ℝ (deRhamCohomology 𝓘(ℝ, Fin 4 → ℂ) F.Points 4)).equivFun
  have hinj := (TauCeti.bijective_deRhamHom 𝓘(ℝ, Fin 4 → ℂ) F.Points 4).1
  have hβ (v) : F.realClass 4 (s (e.symm v)) = deRhamHom 𝓘(ℝ, Fin 4 → ℂ) F.Points 4 (e.symm v) := by
    rw [F.realClass_apply]
    exact congrArg _ (LinearMap.congr_fun hs (e.symm v))
  have hu (v w) (h : F.realClass 4 (s (e.symm v)) = F.realClass 4 (s (e.symm w))) : v = w := by
    rw [hβ, hβ] at h
    exact e.symm.injective (hinj h)
  refine ⟨_, s.comp e.symm.toLinearMap, fun b => ?_, ?_⟩
  · refine ⟨e (deRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) 4 b), ?_, fun w hw => ?_⟩
    · refine (hβ _).trans ((congrArg _ (e.symm_apply_apply _)).trans (F.realClass_apply 4 b).symm)
    · refine hu _ _ (Eq.trans hw ?_)
      exact ((hβ _).trans ((congrArg _ (e.symm_apply_apply _)).trans (F.realClass_apply 4 b).symm)).symm
  · have hfin : Module.Finite ℚ ((TopCat.of F.Points).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 4) :=
      Module.finite_of_finrank_pos (lt_of_lt_of_eq (by decide : 0 < 23)
        (ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.middle_lattice.real_signature.finrank_rational
          F.form F.ne_zero F.mem_homogeneous F.smooth).symm)
    have hc : Countable ((TopCat.of F.Points).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 4) :=
      (Module.finBasis ℚ _).equivFun.toEquiv.countable_iff.mpr inferInstance
    exact (Set.countable_range (coefficientMap (algebraMap ℚ ℝ) (TopCat.of F.Points) 4)).preimage_of_injOn
      (f := fun v => F.realClass 4 (s (e.symm v))) fun v _ w _ h => hu v w h

end HodgeAtoms.SmoothCubicEquation
