module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Chart formula for `projectiveBundleMap`: on an affine chart `V` over an affine
chart `U`, the map restricts to the affine projective-bundle map of the semilinear
section map `s ↦ φ (pullbackSectionsLE s)`, followed by the chart inclusion. -/
theorem projectiveBundleMap_chart
    {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (G : Y.Modules)
    [E.IsQuasicoherent] [G.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ G) [Epi φ]
    (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
    ∃ m : Γ(E, (U : X.Opens)) →ₛₗ[
        (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
        Γ(G, (V : Y.Opens)),
      (∀ s, m s = (φ.app (V : Y.Opens))
        (f.pullbackSectionsLE E (U : X.Opens) (V : Y.Opens) hVU s)) ∧
      ∃ hs : Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range m) = ⊤,
        colimit.ι (projectiveBundleGluingData G).functor V ≫
            projectiveBundleMap f E G φ =
          affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
              m hs ≫
            colimit.ι (projectiveBundleGluingData E).functor U := by
  have chartData : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      ∃ chartMap : Γ(E, (U : X.Opens)) →ₛₗ[
          (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
          Γ(G, (V : Y.Opens)),
        (∀ s, chartMap s =
          (φ.app (V : Y.Opens)) (((Scheme.Modules.pullback f).obj E).presheaf.map
            (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
              (U : X.Opens) s))) ∧
        Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range chartMap) = ⊤ := by
    intro U V hVU
    obtain ⟨m₁, hm₁, hs₁, -⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1.projectiveBundle_map_affine_refinements_agree
        f E G φ U U U.2 U.2 V V V.2 V.2 hVU hVU
        U U.2 le_rfl le_rfl V V.2 le_rfl le_rfl hVU
    exact ⟨m₁, hm₁, hs₁⟩
  let chartMap : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      Γ(E, (U : X.Opens)) →ₛₗ[
        (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
        Γ(G, (V : Y.Opens)) := fun U V hVU => Classical.choose (chartData U V hVU)
  have chartMap_spec : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) (s : Γ(E, (U : X.Opens))),
      chartMap U V hVU s =
        (φ.app (V : Y.Opens)) (((Scheme.Modules.pullback f).obj E).presheaf.map
          (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
            (U : X.Opens) s)) := by
    intro U V hVU s
    exact (Classical.choose_spec (chartData U V hVU)).1 s
  have chartMap_agrees_on_overlaps :
      ∀ (U₁ U₂ : X.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
        (V₁ V₂ : Y.Opens) (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
        (hV₁U₁ : V₁ ≤ f ⁻¹ᵁ U₁) (hV₂U₂ : V₂ ≤ f ⁻¹ᵁ U₂),
        ∃ hspan₁ : Submodule.span (Γ(Y, V₁))
            (Set.range (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤,
        ∃ hspan₂ : Submodule.span (Γ(Y, V₂))
            (Set.range (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤,
          pullback.fst
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₁U₁).op).hom.comp (f.app U₁).hom))
                (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁) hspan₁ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₁, hU₁⟩) =
          pullback.snd
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₂U₂).op).hom.comp (f.app U₂).hom))
                (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂) hspan₂ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₂, hU₂⟩) := by
    intro U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    obtain ⟨m₁, hm₁, hs₁, m₂, hm₂, hs₂, heq⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.projectiveBundle_map_agrees_on_overlaps
        f E G φ U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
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
  refine ⟨chartMap U V hVU, ?_, ?_⟩
  · intro s
    rw [chartMap_spec U V hVU s]
    simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  · have hchartFun : ∃ hs, colimit.ι (projectiveBundleGluingData G).functor V ≫
          projectiveBundleMap f E G φ =
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
            (chartMap U V hVU) hs ≫
          colimit.ι (projectiveBundleGluingData E).functor U := by
      unfold projectiveBundleMap
      dsimp only
      exact (Classical.choose_spec (ExistsUnique.exists
        (existsUnique_projectiveBundleMap_canonical f E G φ chartMap
          chartMap_spec chartMap_agrees_on_overlaps))).2 U V hVU
    exact hchartFun

/-- The canonical projective-bundle map lies over the base map: composing with
the target projection equals the source projection followed by the base map. -/
theorem projectiveBundleMap_comp_projectiveBundleπ
    {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (G : Y.Modules)
    [E.IsQuasicoherent] [G.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ G) [Epi φ] :
    projectiveBundleMap f E G φ ≫ E.projectiveBundleπ =
      G.projectiveBundleπ ≫ f := by
  have chartData : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      ∃ chartMap : Γ(E, (U : X.Opens)) →ₛₗ[
          (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
          Γ(G, (V : Y.Opens)),
        (∀ s, chartMap s =
          (φ.app (V : Y.Opens)) (((Scheme.Modules.pullback f).obj E).presheaf.map
            (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
              (U : X.Opens) s))) ∧
        Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range chartMap) = ⊤ := by
    intro U V hVU
    obtain ⟨m₁, hm₁, hs₁, -⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1.projectiveBundle_map_affine_refinements_agree
        f E G φ U U U.2 U.2 V V V.2 V.2 hVU hVU
        U U.2 le_rfl le_rfl V V.2 le_rfl le_rfl hVU
    exact ⟨m₁, hm₁, hs₁⟩
  let chartMap : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      Γ(E, (U : X.Opens)) →ₛₗ[
        (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
        Γ(G, (V : Y.Opens)) := fun U V hVU => Classical.choose (chartData U V hVU)
  have chartMap_spec : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) (s : Γ(E, (U : X.Opens))),
      chartMap U V hVU s =
        (φ.app (V : Y.Opens)) (((Scheme.Modules.pullback f).obj E).presheaf.map
          (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
            (U : X.Opens) s)) := by
    intro U V hVU s
    exact (Classical.choose_spec (chartData U V hVU)).1 s
  have chartMap_agrees_on_overlaps :
      ∀ (U₁ U₂ : X.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
        (V₁ V₂ : Y.Opens) (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
        (hV₁U₁ : V₁ ≤ f ⁻¹ᵁ U₁) (hV₂U₂ : V₂ ≤ f ⁻¹ᵁ U₂),
        ∃ hspan₁ : Submodule.span (Γ(Y, (V₁ : Y.Opens))) (Set.range (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤,
        ∃ hspan₂ : Submodule.span (Γ(Y, (V₂ : Y.Opens))) (Set.range (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤,
          pullback.fst
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₁U₁).op).hom.comp (f.app (U₁ : X.Opens)).hom))
                (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁) hspan₁ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₁, hU₁⟩) =
          pullback.snd
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData G).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₂U₂).op).hom.comp (f.app (U₂ : X.Opens)).hom))
                (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂) hspan₂ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₂, hU₂⟩) := by
    intro U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    obtain ⟨m₁, hm₁, hs₁, m₂, hm₂, hs₂, heq⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.projectiveBundle_map_agrees_on_overlaps
        f E G φ U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    have hEq₁ : m₁ = chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ := by
      ext s
      calc
        m₁ s = (φ.app V₁) (((Scheme.Modules.pullback f).obj E).presheaf.map
            (homOfLE hV₁U₁).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
              (U₁ : X.Opens) s)) := hm₁ s
        _ = chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s := (chartMap_spec ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s).symm
    have hEq₂ : m₂ = chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ := by
      ext s
      calc
        m₂ s = (φ.app V₂) (((Scheme.Modules.pullback f).obj E).presheaf.map
            (homOfLE hV₂U₂).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
              (U₂ : X.Opens) s)) := hm₂ s
        _ = chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s := (chartMap_spec ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s).symm
    have hspan₁ : Submodule.span (Γ(Y, (V₁ : Y.Opens)))
        (Set.range (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤ := by
      simpa only [hEq₁] using hs₁
    have hspan₂ : Submodule.span (Γ(Y, (V₂ : Y.Opens)))
        (Set.range (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤ := by
      simpa only [hEq₂] using hs₂
    exact ⟨hspan₁, hspan₂, by simpa only [hEq₁, hEq₂] using heq⟩
  unfold projectiveBundleMap
  dsimp only
  exact (Classical.choose_spec (ExistsUnique.exists
    (existsUnique_projectiveBundleMap_canonical f E G φ chartMap
      chartMap_spec chartMap_agrees_on_overlaps))).1

end AlgebraicGeometry.Scheme.Modules
