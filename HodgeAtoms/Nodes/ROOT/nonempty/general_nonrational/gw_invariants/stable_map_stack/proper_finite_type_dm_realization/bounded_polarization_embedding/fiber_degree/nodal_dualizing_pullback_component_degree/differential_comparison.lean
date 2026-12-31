module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.section_comparison_of_iso
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_affine

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

universe u

/-- The cotangent map of an étale morphism is an isomorphism. -/
theorem isIso_schemeDifferentialCotangentMap_of_etale {X Y S : Scheme.{u}} (f : X ⟶ Y)
    [Etale f] (g : Y ⟶ S) {g' : X ⟶ S} (h : f ≫ g = g') :
    IsIso (schemeDifferentialCotangentMap f g h) := by
  obtain ⟨δ, hδ, -⟩ := schemeDifferentialPair_etaleComparison g g' f (𝟙 S)
    (h.trans (Category.comp_id g').symm)
  rw [← schemeDifferentialCotangentMap_eq_of_adj_d f g h hδ]
  exact Iso.isIso_hom δ

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `ν : N → D` be an open immersion over the smooth locus of a nodal curve `D`. A dualizing
differential system on `ω` gives a comparison of the sections of `ν^* ω` and of the differentials
of `N` over the open subsets of the inverse image of the smooth locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.differential_comparison"]
theorem exists_differential_comparison {K : Type u} [Field K] {D N : Scheme.{u}}
    (ρ : D ⟶ Spec (CommRingCat.of K)) [PrestableFamily ρ] {ω : D.Modules}
    (Φ : DualizingDifferentialSystem ρ ω) (ν : N ⟶ D)
    [IsOpenImmersion ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν)] {Ω : N.Modules}
    (e : @Iso N.Modules _ (schemeDifferentialPair (ν ≫ ρ)).1 Ω)
    (he : ∀ x : (ν ⁻¹ᵁ ρ.smoothLocus).toScheme,
      ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν) x ∈ ρ.smoothLocus) :
    ∃ θ : ∀ W : N.Opens, W ≤ ν ⁻¹ᵁ ρ.smoothLocus →
        Γ((Scheme.Modules.pullback ν).obj ω, W) → Γ(Ω, W),
      (∀ (W : N.Opens) (hW : W ≤ ν ⁻¹ᵁ ρ.smoothLocus) (r : Γ(N, W))
        (s : Γ((Scheme.Modules.pullback ν).obj ω, W)), θ W hW (r • s) = r • θ W hW s) ∧
      (∀ (W W' : N.Opens) (hW : W ≤ ν ⁻¹ᵁ ρ.smoothLocus) (i : W' ⟶ W)
        (s : Γ((Scheme.Modules.pullback ν).obj ω, W)),
        θ W' (i.le.trans hW) (((Scheme.Modules.pullback ν).obj ω).presheaf.map i.op s) =
          Ω.presheaf.map i.op (θ W hW s)) ∧
      (∀ (W : N.Opens) (hW : W ≤ ν ⁻¹ᵁ ρ.smoothLocus), Function.Surjective (θ W hW)) ∧
      ∀ (U₀ : D.Opens) (s : Γ(ω, U₀)) (W : N.Opens) (hW : W ≤ ν ⁻¹ᵁ ρ.smoothLocus)
        (hWU : W ≤ ν ⁻¹ᵁ U₀) (r b : Γ(N, W)),
        θ W hW (ν.pullbackSectionsLE ω U₀ W hWU s) =
            r • e.hom.app W ((schemeDifferentialPair (ν ≫ ρ)).2.d b) →
          (Φ.iso ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν) he).hom.app ((ν ⁻¹ᵁ ρ.smoothLocus).ι ⁻¹ᵁ W)
              (((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν).pullbackSectionsLE ω U₀
                ((ν ⁻¹ᵁ ρ.smoothLocus).ι ⁻¹ᵁ W) (fun _ hx => hWU hx) s) =
            (ν ⁻¹ᵁ ρ.smoothLocus).ι.app W r •
              (schemeDifferentialPair (((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν) ≫ ρ)).2.d
                ((ν ⁻¹ᵁ ρ.smoothLocus).ι.app W b) := by
  let Us : N.Opens := ν ⁻¹ᵁ ρ.smoothLocus
  let φ := Φ.iso (Us.ι ≫ ν) he
  let cot := schemeDifferentialCotangentMap Us.ι (ν ≫ ρ) (Category.assoc Us.ι ν ρ).symm
  have hcot : IsIso cot := isIso_schemeDifferentialCotangentMap_of_etale _ _ _
  let Θ : (Scheme.Modules.pullback Us.ι).obj ((Scheme.Modules.pullback ν).obj ω) ≅
      (Scheme.Modules.pullback Us.ι).obj Ω :=
    (Scheme.Modules.pullbackComp Us.ι ν).app ω ≪≫ φ ≪≫ (asIso cot).symm ≪≫
      (Scheme.Modules.pullback Us.ι).mapIso e
  obtain ⟨θ, hsmul, hmap, hsurj, hθ⟩ :=
    exists_section_comparison_of_iso ((Scheme.Modules.pullback ν).obj ω) Ω Us Θ
  refine ⟨θ, hsmul, hmap, hsurj, fun U₀ s W hW hWU r b h => ?_⟩
  have hinj : ∀ {F G : Us.toScheme.Modules} (α : F ⟶ G) [IsIso α] (O : Us.toScheme.Opens),
      Function.Injective (α.app O) := fun α _ O =>
    (ConcreteCategory.bijective_of_isIso (α.app O)).1
  let Y := φ.hom.app (Us.ι ⁻¹ᵁ W) ((Us.ι ≫ ν).pullbackSectionsLE ω U₀ (Us.ι ⁻¹ᵁ W)
    (fun _ hx => hWU hx) s)
  have h₁ : Θ.hom.app (Us.ι ⁻¹ᵁ W) (Us.ι.pullbackSections _ W
      (ν.pullbackSectionsLE ω U₀ W hWU s)) =
      ((Scheme.Modules.pullback Us.ι).map e.hom).app (Us.ι ⁻¹ᵁ W)
        ((inv cot).app (Us.ι ⁻¹ᵁ W) Y) := by
    have hc := Scheme.Hom.pullbackSectionsLE_comp_hom ν ω U₀ Us.ι W hWU
      (le_refl (Us.ι ⁻¹ᵁ W)) s
    rw [Scheme.Hom.pullbackSectionsLE_self] at hc
    change (((Scheme.Modules.pullbackComp Us.ι ν).hom.app ω) ≫ φ.hom ≫ inv cot ≫
      (Scheme.Modules.pullback Us.ι).map e.hom).app (Us.ι ⁻¹ᵁ W) _ = _
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hc]
  have h₂ := hθ W hW (ν.pullbackSectionsLE ω U₀ W hWU s)
  rw [h, h₁, map_smulₛₗ, ← Scheme.Hom.pullbackSections_naturality,
    ← Scheme.Modules.Hom.app_smul] at h₂
  have h₃ := congrArg (cot.app (Us.ι ⁻¹ᵁ W)) (hinj _ _ h₂)
  have h₄ : cot.app (Us.ι ⁻¹ᵁ W) ((inv cot).app (Us.ι ⁻¹ᵁ W) Y) = Y := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, IsIso.inv_hom_id]
    rfl
  have h₅ : cot.app (Us.ι ⁻¹ᵁ W) (Us.ι.pullbackSections _ W
      ((schemeDifferentialPair (ν ≫ ρ)).2.d b)) =
      (schemeDifferentialPair ((Us.ι ≫ ν) ≫ ρ)).2.d (Us.ι.app W b) := by
    have hd := schemeDifferentialCotangentMap_pullbackSectionsLE_d Us.ι (ν ≫ ρ)
      (Category.assoc Us.ι ν ρ).symm W (Us.ι ⁻¹ᵁ W) le_rfl b
    rwa [Scheme.Hom.pullbackSectionsLE_self, ← Scheme.Hom.app_eq_appLE] at hd
  rw [h₄, Scheme.Modules.Hom.app_smul, h₅] at h₃
  exact h₃.symm

end HodgeAtoms
