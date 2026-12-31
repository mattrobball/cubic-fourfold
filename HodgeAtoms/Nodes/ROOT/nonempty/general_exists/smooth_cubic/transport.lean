module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import TauCeti.Geometry.Manifold.DeRham.Map
public import Mathlib.Geometry.Manifold.Instances.Real
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_square_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficient_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.integral_diffeomorph
import SymplecticGeometry.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear
-- The library topology on the projectivization is the one of its charts.
attribute [-instance] ComplexProjectiveSpace.instTopologicalSpace

namespace SmoothCubicEquation

variable {F₀ F : SmoothCubicEquation}

/-- Forms with the same class have the same pairings. -/
theorem pairing_congr {b b' c c' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4}
    (hb : F.realClass 4 b = F.realClass 4 b') (hc : F.realClass 4 c = F.realClass 4 c') :
    F.pairing b c = F.pairing b' c' := by
  rw [← F.intersectionPairing_realClass, ← F.intersectionPairing_realClass, hb, hc]

/-- The class of a wedge product depends only on the classes of the factors. -/
theorem realClass_closedWedge_congr {k l : ℕ}
    {b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k}
    {c c' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points l}
    (hb : F.realClass k b = F.realClass k b') (hc : F.realClass l c = F.realClass l c') :
    F.realClass (k + l) (F.closedWedge b c) = F.realClass (k + l) (F.closedWedge b' c') := by
  apply coefficientMap_ofReal_injective
  refine (F.coefficientMap_realClass _ _).trans (Eq.trans ?_ (F.coefficientMap_realClass _ _).symm)
  rw [F.deRhamClass_closedWedge, F.deRhamClass_closedWedge, ← F.coefficientMap_realClass,
    ← F.coefficientMap_realClass, ← F.coefficientMap_realClass, ← F.coefficientMap_realClass, hb, hc]

/-- The class of the pullback of a closed form is the pullback of its class. -/
theorem realClass_mpullback (f : F₀.Points → F.Points)
    (hf : ContMDiff 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ∞ f) (k : ℕ)
    (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k) :
    F₀.realClass k (TauCeti.closedForms.mpullback f hf k b) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.ofHom ⟨f, hf.continuous⟩) k).hom (F.realClass k b) := by
  rw [F₀.realClass_apply, F.realClass_apply, ← TauCeti.deRhamCohomology.map_mk]
  exact TauCeti.deRhamHom_map hf k _

/-- The pullback of a rational class is rational. -/
theorem exists_rational_mpullback (f : F₀.Points → F.Points)
    (hf : ContMDiff 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ∞ f) {k : ℕ}
    {b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k}
    (h : ∃ u, coefficientMap (algebraMap ℚ ℝ) (TopCat.of F.Points) k u = F.realClass k b) :
    ∃ u, coefficientMap (algebraMap ℚ ℝ) (TopCat.of F₀.Points) k u =
      F₀.realClass k (TauCeti.closedForms.mpullback f hf k b) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
    (TopCat.ofHom ⟨f, hf.continuous⟩) k).hom u, ?_⟩
  refine (singularCohomologyMap_coefficientMap (algebraMap ℚ ℝ) _ k u).symm.trans ?_
  exact (congrArg _ hu).trans (realClass_mpullback f hf k b).symm

/-- Pullback along a diffeomorphism is injective on classes. -/
theorem realClass_eq_of_mpullback
    (ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points) {k : ℕ}
    {b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k}
    (h : F₀.realClass k (TauCeti.closedForms.mpullback ψ ψ.contMDiff k b) =
      F₀.realClass k (TauCeti.closedForms.mpullback ψ ψ.contMDiff k b')) :
    F.realClass k b = F.realClass k b' := by
  have hback (c : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k) :
      TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff k
        (TauCeti.closedForms.mpullback ψ ψ.contMDiff k c) = c := by
    apply Subtype.ext
    rw [TauCeti.closedForms.coe_mpullback, TauCeti.closedForms.coe_mpullback]
    apply Subtype.ext
    rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.SmoothForm.coe_mpullback]
    refine (TauCeti.mpullback_comp (ψ.symm.contMDiff.mdifferentiable (by simp))
      (ψ.contMDiff.mdifferentiable (by simp)) c.1.val).symm.trans ?_
    rw [show (ψ : F₀.Points → F.Points) ∘ ψ.symm = id from funext ψ.apply_symm_apply]
    exact TauCeti.mpullback_id c.1.val
  rw [← hback b, ← hback b']
  exact (realClass_mpullback ψ.symm ψ.symm.contMDiff k _).trans
    ((congrArg _ h).trans (realClass_mpullback ψ.symm ψ.symm.contMDiff k _).symm)

/-- If a diffeomorphism of smooth cubic fourfolds is, inside projective space, homotopic to the
inclusion, then it preserves the class of the Kähler form. -/
theorem realClass_mpullback_kahlerForm
    (ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points)
    (K : F₀.Points × Set.Icc (0 : ℝ) 1 → ℙ ℂ (Fin (5 + 1) → ℂ))
    (hK : ContMDiff (𝓘(ℝ, Fin 4 → ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, Fin 5 → ℂ) ∞ K)
    (hK0 : ∀ x, K (x, 0) = F₀.toProjective x) (hK1 : ∀ x, K (x, 1) = F.toProjective (ψ x)) :
    F₀.realClass 2 (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 F.closedKahlerForm) =
      F₀.realClass 2 F₀.closedKahlerForm := by
  have hc := (isKahler_normalizedFubiniStudyForm 5).isClosed.mem_closedForms
  have h1 := TauCeti.SmoothForm.mpullback_sub_mem_exactForms_of_homotopy F₀.contMDiff_toProjective
    (F.contMDiff_toProjective.comp ψ.contMDiff) hK hK0 hK1 hc
  have h2 : TauCeti.SmoothForm.mpullback (F.toProjective ∘ ψ)
      (F.contMDiff_toProjective.comp ψ.contMDiff) (normalizedFubiniStudyForm 5) =
      (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 F.closedKahlerForm).1 := by
    rw [TauCeti.closedForms.coe_mpullback, F.coe_closedKahlerForm, F.kahlerForm_def]
    exact LinearMap.congr_fun (TauCeti.SmoothForm.mpullback_comp ψ F.toProjective ψ.contMDiff
      F.contMDiff_toProjective) _
  rw [h2, ← F₀.kahlerForm_def, ← F₀.coe_closedKahlerForm] at h1
  rw [F₀.realClass_apply, F₀.realClass_apply]
  refine congrArg _ ?_
  exact ((TauCeti.deRhamCohomology.mk_eq_mk_iff 𝓘(ℝ, Fin 4 → ℂ) 2 _ _).mpr h1).symm

/-- Such a diffeomorphism preserves the class of the square of the Kähler form. -/
theorem realClass_mpullback_kahlerSquare
    (ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points)
    (hψ : F₀.realClass 2 (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 F.closedKahlerForm) =
      F₀.realClass 2 F₀.closedKahlerForm) :
    F₀.realClass 4 (TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 F.kahlerSquare) =
      F₀.realClass 4 F₀.kahlerSquare := by
  have h1 : TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 F.kahlerSquare =
      F₀.closedWedge (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 F.closedKahlerForm)
        (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 F.closedKahlerForm) := by
    apply Subtype.ext
    rw [TauCeti.closedForms.coe_mpullback, F.coe_kahlerSquare]
    refine Eq.trans ?_ (F₀.coe_closedWedge
      (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 F.closedKahlerForm)
      (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 F.closedKahlerForm)).symm
    rw [TauCeti.closedForms.coe_mpullback, F.coe_closedKahlerForm]
    exact TauCeti.SmoothForm.mpullback_wedge (k := 2) (l := 2) ψ ψ.contMDiff F.kahlerForm F.kahlerForm
  rw [h1, F₀.kahlerSquare_def]
  exact realClass_closedWedge_congr hψ hψ

/-- A diffeomorphism of smooth cubic fourfolds that preserves the class of the Kähler form preserves
the integral of the wedge product of closed four-forms. -/
@[blueprint "nl_pairing_transport"]
theorem pairing_mpullback
    (ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points)
    (hψ : F₀.realClass 2 (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 F.closedKahlerForm) =
      F₀.realClass 2 F₀.closedKahlerForm)
    (b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    F₀.pairing (TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 b)
        (TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 b') = F.pairing b b' := by
  have hp (c c' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
      F₀.pairing (TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 c)
        (TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 c') =
      TauCeti.integralTopForm F₀.orientation (TauCeti.mpullback 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ψ
        (TauCeti.SmoothForm.wedge c.1 c'.1).val) := by
    rw [F₀.pairing_def, TauCeti.closedForms.coe_mpullback, TauCeti.closedForms.coe_mpullback,
      ← TauCeti.SmoothForm.mpullback_wedge, TauCeti.SmoothForm.coe_mpullback]
  have hdim : Module.finrank ℝ (Fin 4 → ℂ) = 4 + 4 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Fin 4 → ℂ), Complex.finrank_real_complex]; simp
  have h1 := F.pairing_kahlerSquare_pos
  have h2 : 0 < F₀.pairing (TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 F.kahlerSquare)
      (TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 F.kahlerSquare) := by
    rw [pairing_congr (realClass_mpullback_kahlerSquare ψ hψ) (realClass_mpullback_kahlerSquare ψ hψ)]
    exact F₀.pairing_kahlerSquare_pos
  rw [hp] at h2
  rw [F.pairing_def] at h1
  rw [hp, F.pairing_def]
  exact integralTopForm_mpullback_diffeomorph F₀.orientation F.orientation hdim hdim ψ _ h1 h2 _

end SmoothCubicEquation

end HodgeAtoms
