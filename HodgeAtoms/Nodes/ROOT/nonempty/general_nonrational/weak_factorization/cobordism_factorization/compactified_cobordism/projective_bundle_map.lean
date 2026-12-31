module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.global_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1


universe u

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

/-!
The parent map is the unique morphism supplied by the global-map child.  Its
underlying bundles and projections are Hironaka's existing projectiveBundle
and projectiveBundleπ; no second projective-map structure is introduced.
-/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map"]
noncomputable def projectiveBundleMap
    {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (F : Y.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent]
    (φ : ((Scheme.Modules.pullback f).obj E) ⟶ F) [Epi φ] :
    F.projectiveBundle ⟶ E.projectiveBundle := by
  let chartData : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      ∃ chartMap : Γ(E, (U : X.Opens)) →ₛₗ[
          (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
          Γ(F, (V : Y.Opens)),
        (∀ s, chartMap s =
          (φ.app (V : Y.Opens)) (((Scheme.Modules.pullback f).obj E).presheaf.map
            (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
              (U : X.Opens) s))) ∧
        Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range chartMap) = ⊤ := by
    intro U V hVU
    obtain ⟨m₁, hm₁, hs₁, m₂, hm₂, hs₂, mW, hmW, hsW, heq₁, heq₂⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1.projectiveBundle_map_affine_refinements_agree
        f E F φ U U U.2 U.2 V V V.2 V.2 hVU hVU
        U U.2 le_rfl le_rfl V V.2 le_rfl le_rfl hVU
    exact ⟨m₁, hm₁, hs₁⟩
  let chartMap : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      Γ(E, (U : X.Opens)) →ₛₗ[
        (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
        Γ(F, (V : Y.Opens)) := fun U V hVU => Classical.choose (chartData U V hVU)
  have chartMap_spec : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) (s : Γ(E, (U : X.Opens))),
      chartMap U V hVU s =
        (φ.app (V : Y.Opens)) (((Scheme.Modules.pullback f).obj E).presheaf.map
          (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
            (U : X.Opens) s)) := by
    intro U V hVU s
    exact (Classical.choose_spec (chartData U V hVU)).1 s
  have chartMap_spans : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range (chartMap U V hVU)) = ⊤ := by
    intro U V hVU
    exact (Classical.choose_spec (chartData U V hVU)).2
  have chartMap_agrees_on_overlaps :
      ∀ (U₁ U₂ : X.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
        (V₁ V₂ : Y.Opens) (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
        (hV₁U₁ : V₁ ≤ f ⁻¹ᵁ U₁) (hV₂U₂ : V₂ ≤ f ⁻¹ᵁ U₂),
        ∃ hspan₁ : Submodule.span (Γ(Y, V₁))
            (Set.range (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤,
        ∃ hspan₂ : Submodule.span (Γ(Y, V₂))
            (Set.range (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤,
          pullback.fst
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₁U₁).op).hom.comp (f.app U₁).hom))
                (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁) hspan₁ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₁, hU₁⟩) =
          pullback.snd
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₂U₂).op).hom.comp (f.app U₂).hom))
                (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂) hspan₂ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₂, hU₂⟩) := by
    intro U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    obtain ⟨m₁, hm₁, hs₁, m₂, hm₂, hs₂, heq⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.projectiveBundle_map_agrees_on_overlaps
        f E F φ U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    have hEq₁ : m₁ = chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ := by
      ext s
      calc
        m₁ s = (φ.app V₁) (((Scheme.Modules.pullback f).obj E).presheaf.map
            (homOfLE hV₁U₁).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app U₁ s)) := hm₁ s
        _ = chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s := (chartMap_spec ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s).symm
    have hEq₂ : m₂ = chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ := by
      ext s
      calc
        m₂ s = (φ.app V₂) (((Scheme.Modules.pullback f).obj E).presheaf.map
            (homOfLE hV₂U₂).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app U₂ s)) := hm₂ s
        _ = chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s := (chartMap_spec ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s).symm
    have hsMap₁ : Submodule.span (Γ(Y, V₁))
        (Set.range (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤ := by
      simpa only [hEq₁] using hs₁
    have hsMap₂ : Submodule.span (Γ(Y, V₂))
        (Set.range (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤ := by
      simpa only [hEq₂] using hs₂
    exact ⟨hsMap₁, hsMap₂, by simpa only [hEq₁, hEq₂] using heq⟩
  exact Classical.choose (ExistsUnique.exists
    (existsUnique_projectiveBundleMap_canonical f E F φ chartMap chartMap_spec
      chartMap_agrees_on_overlaps))

end AlgebraicGeometry.Scheme.Modules
