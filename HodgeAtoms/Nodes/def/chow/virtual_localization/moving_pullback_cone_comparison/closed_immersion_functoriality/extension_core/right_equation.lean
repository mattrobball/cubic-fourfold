module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_lifts
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- Transport a lift along the identifications of the intermediate closed immersion. -/
theorem coneSpecialization_rightEquation {Z U : Scheme.{0}} {r j h : Z ⟶ U}
    [AlgebraicGeometry.IsClosedImmersion r] (hr : r = h) (hj : h = j)
    (x : Γ(U, ⊤)) (a : Γ(j.ker.sheaf, ⊤)) (ha : j.ker.sheafι.app ⊤ a = x)
    (y : Γ(r.conormal.obj, ⊤)) (P : Γ(U, ⊤) → Prop)
    (H : ∃ σ : Γ(r.ker.sheaf, ⊤), y = -(Scheme.Modules.Hom.app r.conormalObjIsoPullbackKer.inv ⊤
      (r.pullbackSections r.ker.sheaf ⊤ σ)) ∧ P (r.ker.sheafι.app ⊤ σ))
    (test : ∀ b σ : Γ(h.ker.sheaf, ⊤), h.ker.sheafι.app ⊤ b = x → P (h.ker.sheafι.app ⊤ σ) →
      h.pullbackSections h.ker.sheaf ⊤ b = h.pullbackSections h.ker.sheaf ⊤ σ) :
    ∃ b : Γ(r.ker.sheaf, ⊤), r.ker.sheafι.app ⊤ b = x ∧
      y = -(Scheme.Modules.Hom.app r.conormalObjIsoPullbackKer.inv ⊤
        (r.pullbackSections r.ker.sheaf ⊤ b)) := by
  subst j
  subst h
  obtain ⟨σ,hy,hσ⟩ := H
  exact ⟨a, ha, by rw [test a σ ha hσ]; exact hy⟩
end HodgeAtoms
