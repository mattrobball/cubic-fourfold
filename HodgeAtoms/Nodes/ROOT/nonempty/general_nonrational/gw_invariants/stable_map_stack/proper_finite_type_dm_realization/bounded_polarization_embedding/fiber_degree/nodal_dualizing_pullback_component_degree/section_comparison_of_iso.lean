module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

universe u

/-- An isomorphism between the restrictions of two modules to an open subset, read on sections:
linear bijections over every smaller open subset, compatible with restriction. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.section_comparison_of_iso"]
theorem exists_section_comparison_of_iso {X : Scheme.{u}} (M Ω : X.Modules) (Us : X.Opens)
    (Θ : (Scheme.Modules.pullback Us.ι).obj M ≅ (Scheme.Modules.pullback Us.ι).obj Ω) :
    ∃ θ : ∀ W : X.Opens, W ≤ Us → Γ(M, W) → Γ(Ω, W),
      (∀ (W : X.Opens) (hW : W ≤ Us) (r : Γ(X, W)) (s : Γ(M, W)),
        θ W hW (r • s) = r • θ W hW s) ∧
      (∀ (W W' : X.Opens) (hW : W ≤ Us) (i : W' ⟶ W) (s : Γ(M, W)),
        θ W' (i.le.trans hW) (M.presheaf.map i.op s) = Ω.presheaf.map i.op (θ W hW s)) ∧
      (∀ (W : X.Opens) (hW : W ≤ Us), Function.Surjective (θ W hW)) ∧
      ∀ (W : X.Opens) (hW : W ≤ Us) (s : Γ(M, W)),
        Us.ι.pullbackSections Ω W (θ W hW s) =
          Θ.hom.app (Us.ι ⁻¹ᵁ W) (Us.ι.pullbackSections M W s) := by
  have hb : ∀ (F : X.Modules) (W : X.Opens), W ≤ Us →
      Function.Bijective (Us.ι.pullbackSections F W) := fun F W hW =>
    Us.ι.bijective_pullbackSections_of_le_opensRange F W (by rwa [Scheme.Opens.opensRange_ι])
  let θ : ∀ W : X.Opens, W ≤ Us → Γ(M, W) → Γ(Ω, W) := fun W hW s =>
    (Equiv.ofBijective _ (hb Ω W hW)).symm
      (Θ.hom.app (Us.ι ⁻¹ᵁ W) (Us.ι.pullbackSections M W s))
  have hθ : ∀ (W : X.Opens) (hW : W ≤ Us) (s : Γ(M, W)),
      Us.ι.pullbackSections Ω W (θ W hW s) =
        Θ.hom.app (Us.ι ⁻¹ᵁ W) (Us.ι.pullbackSections M W s) := fun W hW s =>
    (Equiv.ofBijective _ (hb Ω W hW)).apply_symm_apply _
  have hΘinj : ∀ W : Us.toScheme.Opens, Function.Bijective (Θ.hom.app W) := fun W =>
    ConcreteCategory.bijective_of_isIso (Θ.hom.app W)
  refine ⟨θ, fun W hW r s => ?_, fun W W' hW i s => ?_, fun W hW x => ?_, hθ⟩
  · apply (hb Ω W hW).1
    rw [hθ W hW, map_smulₛₗ, Scheme.Modules.Hom.app_smul, map_smulₛₗ, hθ W hW]
  · apply (hb Ω W' (i.le.trans hW)).1
    rw [hθ W' (i.le.trans hW), ← Scheme.Hom.pullbackSections_restrict,
      ← Scheme.Hom.pullbackSections_restrict, hθ W hW]
    exact PresheafOfModules.naturality_apply Θ.hom.val
      ((TopologicalSpace.Opens.map Us.ι.base).map i).op (Us.ι.pullbackSections M W s)
  · obtain ⟨m, hm⟩ := (hΘinj (Us.ι ⁻¹ᵁ W)).2 (Us.ι.pullbackSections Ω W x)
    obtain ⟨s, rfl⟩ := (hb M W hW).2 m
    exact ⟨s, (hb Ω W hW).1 (by rw [hθ W hW, hm])⟩

end HodgeAtoms
