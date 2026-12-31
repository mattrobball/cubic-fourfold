module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Etale.Basic

universe u

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map

/-!
# Compatibility of projective-bundle maps on overlaps

For two affine charts of the source projective bundle lying over affine opens
`V₁` and `V₂`, form their scheme-theoretic overlap as the categorical pullback
of the chart inclusions into `F.projectiveBundle`. The section maps induced by
the pullback unit and `φ` give morphisms from each chart to the target glued
projective bundle. This proposition asserts that their restrictions along the
two projections from the entire pullback agree. No affine presentation of the
overlap is assumed.
-/

/-- The maps on two affine projective-bundle charts induced by the pullback
unit and a fixed epimorphism agree after restriction to the entire
scheme-theoretic overlap of those charts. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap"]
theorem projectiveBundle_map_agrees_on_overlaps
    {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (F : Y.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent]
    (φ : ((Scheme.Modules.pullback f).obj E) ⟶ F) [Epi φ]
    (U₁ U₂ : X.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (V₁ V₂ : Y.Opens) (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
    (hV₁U₁ : V₁ ≤ f ⁻¹ᵁ U₁) (hV₂U₂ : V₂ ≤ f ⁻¹ᵁ U₂) :
    ∃ m₁ : Γ(E, U₁) →ₛₗ[
        (Y.presheaf.map (homOfLE hV₁U₁).op).hom.comp (f.app U₁).hom]
        Γ(F, V₁),
      (∀ s, m₁ s = (φ.app V₁) (((Scheme.Modules.pullback f).obj E).presheaf.map
        ((homOfLE hV₁U₁).op)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app U₁ s))) ∧
      ∃ hs₁ : Submodule.span (Γ(Y, V₁)) (Set.range m₁) = ⊤,
      ∃ m₂ : Γ(E, U₂) →ₛₗ[
          (Y.presheaf.map (homOfLE hV₂U₂).op).hom.comp (f.app U₂).hom]
          Γ(F, V₂),
        (∀ s, m₂ s = (φ.app V₂) (((Scheme.Modules.pullback f).obj E).presheaf.map
          ((homOfLE hV₂U₂).op)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app U₂ s))) ∧
        ∃ hs₂ : Submodule.span (Γ(Y, V₂)) (Set.range m₂) = ⊤,
          pullback.fst
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₁U₁).op).hom.comp (f.app U₁).hom))
                m₁ hs₁ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₁, hU₁⟩) =
          pullback.snd
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData F).functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((Y.presheaf.map (homOfLE hV₂U₂).op).hom.comp (f.app U₂).hom))
                m₂ hs₂ ≫
              colimit.ι (projectiveBundleGluingData E).functor ⟨U₂, hU₂⟩) := by
  obtain ⟨m₁, hm₁, hs₁, m₂, hm₂, hs₂, _, _, _, _, _⟩ :=
    overlap.child1.projectiveBundle_map_affine_refinements_agree f E F φ
      U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
      ⊥ (isAffineOpen_bot X) bot_le bot_le
      ⊥ (isAffineOpen_bot Y) bot_le bot_le bot_le
  refine ⟨m₁, hm₁, hs₁, m₂, hm₂, hs₂, ?_⟩
  let D := projectiveBundleGluingData F
  apply Scheme.Cover.hom_ext
    (D.cover.intersectionOfLocallyDirected ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩)
  intro k
  rcases k with ⟨W, hW₁, hW₂⟩
  refine (pullback.lift_fst_assoc _ _ _ _).trans (Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm)
  let W₀ : Y.affineOpens := W
  have hW₁' : W₀ ≤ ⟨V₁, hV₁⟩ := leOfHom (X := Y.affineOpens) hW₁
  have hW₂' : W₀ ≤ ⟨V₂, hV₂⟩ := leOfHom (X := Y.affineOpens) hW₂
  change D.functor.map (homOfLE (X := Y.affineOpens) hW₁') ≫ _ =
    D.functor.map (homOfLE (X := Y.affineOpens) hW₂') ≫ _
  let 𝒱 : Scheme.OpenCover.{u} (D.functor.obj W₀) :=
    { I₀ := { p : X.affineOpens × Y.affineOpens //
        p.1.1 ≤ U₁ ∧ p.1.1 ≤ U₂ ∧ p.2.1 ≤ W₀.1 ∧ p.2.1 ≤ f ⁻¹ᵁ p.1.1 }
      X q := D.functor.obj q.1.2
      f q := D.functor.map (homOfLE (X := Y.affineOpens) (show q.1.2 ≤ W₀ from q.2.2.2.1))
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun z ↦ ?_, fun q ↦ ?_⟩
        · let w : W₀.1 := D.natTrans.app W₀ z
          let y : Y := W₀.1.ι w
          have hyW : y ∈ W₀.1 := by
            rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]
            exact ⟨w, rfl⟩
          have hyU₁ : f.base y ∈ U₁ := hV₁U₁ (hW₁' hyW)
          have hyU₂ : f.base y ∈ U₂ := hV₂U₂ (hW₂' hyW)
          obtain ⟨T, hT, hfyT, hTU⟩ :=
            exists_isAffineOpen_mem_and_subset (U := U₁ ⊓ U₂) ⟨hyU₁, hyU₂⟩
          have hT₁ : T ≤ U₁ := fun a ha => (hTU ha).1
          have hT₂ : T ≤ U₂ := fun a ha => (hTU ha).2
          obtain ⟨W', hW', hyW', hW'sub⟩ :=
            exists_isAffineOpen_mem_and_subset (U := W₀.1 ⊓ f ⁻¹ᵁ T) ⟨hyW, hfyT⟩
          have hW'W : W' ≤ W₀.1 := fun a ha => (hW'sub ha).1
          have hW'T : W' ≤ f ⁻¹ᵁ T := fun a ha => (hW'sub ha).2
          let q : { p : X.affineOpens × Y.affineOpens //
              p.1.1 ≤ U₁ ∧ p.1.1 ≤ U₂ ∧ p.2.1 ≤ W₀.1 ∧ p.2.1 ≤ f ⁻¹ᵁ p.1.1 } :=
            ⟨(⟨T, hT⟩, ⟨W', hW'⟩), hT₁, hT₂, hW'W, hW'T⟩
          use q
          obtain ⟨w', hw'⟩ : ∃ w' : W', W'.ι w' = y := by
            simpa [Scheme.Opens.range_ι] using hyW'
          obtain ⟨z', hz', _⟩ :=
            Scheme.exists_preimage_of_isPullback
              (D.equifibered (homOfLE (X := Y.affineOpens) (show (⟨W', hW'⟩ : Y.affineOpens) ≤ W₀ from hW'W))) z w' (by
                apply W₀.1.ι.injective
                change y = (Y.homOfLE hW'W ≫ W₀.1.ι) w'
                rw [Scheme.homOfLE_ι]
                exact hw'.symm)
          exact ⟨z', hz'⟩
        · dsimp only
          apply MorphismProperty.of_isPullback
            (D.equifibered (homOfLE (X := Y.affineOpens) (show q.1.2 ≤ W₀ from q.2.2.2.1))).flip
          exact inferInstanceAs (IsOpenImmersion (Y.homOfLE q.2.2.2.1)) }
  apply 𝒱.hom_ext
  rintro ⟨⟨⟨T, hT⟩, ⟨W', hW'⟩⟩, hT₁, hT₂, hW'W, hW'T⟩
  dsimp only [𝒱]
  refine (Functor.map_comp_assoc D.functor _ _ _).symm.trans
    (Eq.trans ?_ (Functor.map_comp_assoc D.functor _ _ _))
  obtain ⟨m₁', hm₁', hs₁', m₂', hm₂', hs₂', mW, _, hsW, hEq₁, hEq₂⟩ :=
    overlap.child1.projectiveBundle_map_affine_refinements_agree f E F φ
      U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
      T hT hT₁ hT₂ W' hW' (hW'W.trans hW₁') (hW'W.trans hW₂') hW'T
  have hm₁_eq : m₁' = m₁ := LinearMap.ext fun s => (hm₁' s).trans (hm₁ s).symm
  have hm₂_eq : m₂' = m₂ := LinearMap.ext fun s => (hm₂' s).trans (hm₂ s).symm
  subst hm₁_eq hm₂_eq
  exact hEq₁.symm.trans hEq₂

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
