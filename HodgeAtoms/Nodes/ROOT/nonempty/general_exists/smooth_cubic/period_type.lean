module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.restricted_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.type_pairing

public section

open MvPolynomial TauCeti Projectivization
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

-- The library topology on the projectivization is the one of its charts.
attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

/-- Let `ψ` be a diffeomorphism of smooth cubic fourfolds that preserves the class of the Kähler
form, and `w` the pullback of a part of the period form of the target. Then `w` pairs to zero with
every class whose transport to the target is of type `(2,2)`. -/
@[blueprint "nl_period_type_transport"]
theorem pairing_eq_zero_of_transport (F₀ E : SmoothCubicEquation)
    (ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ E.Points)
    (hψ : F₀.realClass 2 (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 E.closedKahlerForm) =
      F₀.realClass 2 F₀.closedKahlerForm)
    (hgrad : ∀ x : Fin 6 → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i E.form) ≠ 0)
    (Ω : SmoothForm 𝓘(ℝ, Fin 5 → ℂ) (ℙ ℂ (Fin (5 + 1) → ℂ)) ℂ 4)
    (hΩ : ∀ (x : puncturedSpace (Fin (5 + 1) → ℂ)) (v : Fin 4 → Fin (5 + 1) → ℂ),
      Ω.val (mkNonzero ℂ 5 x) (fun j => mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ)
        (mkNonzero ℂ 5) x (v j)) = periodLift (n := 4) E.form x v)
    (L : ℂ →L[ℝ] ℝ) (w b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F₀.Points 4)
    (hw : w.1 = SmoothForm.mapCoeff L (SmoothForm.mpullback (E.toProjective ∘ ψ)
      (E.contMDiff_toProjective.comp ψ.contMDiff) Ω))
    (hb : E.complexClass (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 b) ∈
      (deRhamClass (E := Fin 4 → ℂ) E.Points).2 2 2) :
    F₀.pairing w b = 0 := by
  obtain ⟨W, hW⟩ : ∃ W, W = SmoothForm.mpullback E.toProjective E.contMDiff_toProjective Ω :=
    ⟨_, rfl⟩
  have hWc : mextDeriv W.val = 0 := by
    rw [hW]
    exact E.mextDeriv_restrict_eq_zero hgrad Ω hΩ
  have hw'c : SmoothForm.mapCoeff L W ∈ TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) E.Points 4 := by
    rw [TauCeti.mem_closedForms, SmoothForm.coe_mapCoeff,
      mextDeriv_mapCoeff L (W.isSmoothForm.of_le (by simp)), hWc, RoughForm.mapCoeff_zero]
  have h := E.pairing_eq_zero_of_type W hWc
    (fun p => by rw [hW]; exact E.type_restrict hgrad Ω hΩ p) L ⟨_, hw'c⟩
    (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 b) rfl hb
  have hwψ : TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 ⟨_, hw'c⟩ = w := by
    apply Subtype.ext
    rw [TauCeti.closedForms.coe_mpullback, hw, SmoothForm.mpullback_comp ψ E.toProjective
      ψ.contMDiff E.contMDiff_toProjective]
    change SmoothForm.mpullback ψ ψ.contMDiff (SmoothForm.mapCoeff L W) = _
    rw [SmoothForm.mpullback_mapCoeff, hW]
    rfl
  have hbψ : TauCeti.closedForms.mpullback ψ ψ.contMDiff 4
      (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 b) = b := by
    apply Subtype.ext
    rw [TauCeti.closedForms.coe_mpullback, TauCeti.closedForms.coe_mpullback]
    have hc := LinearMap.congr_fun (SmoothForm.mpullback_comp (F := ℝ) (k := 4) ψ ψ.symm
      ψ.contMDiff ψ.symm.contMDiff) b.1
    have hid : (ψ.symm ∘ ψ : F₀.Points → F₀.Points) = id := funext ψ.symm_apply_apply
    refine hc.symm.trans (Subtype.ext ?_)
    rw [SmoothForm.coe_mpullback, hid, TauCeti.mpullback_id]
  have key := (SmoothCubicEquation.pairing_mpullback ψ hψ _ _).trans h
  rwa [hwψ, hbψ] at key

end HodgeAtoms
