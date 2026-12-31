module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.flat_rees_base_change
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

universe u

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1

/-- On common affine refinements of two projective-bundle chart domains, the
section maps induced by the pullback unit and an epimorphism give compatible
affine projective-bundle maps after passage to the target gluing colimit. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1"]
theorem projectiveBundle_map_affine_refinements_agree
    {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (F : Y.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent]
    (φ : ((Scheme.Modules.pullback f).obj E) ⟶ F) [Epi φ]
    (U₁ U₂ : X.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (V₁ V₂ : Y.Opens) (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
    (hV₁U₁ : V₁ ≤ f ⁻¹ᵁ U₁) (hV₂U₂ : V₂ ≤ f ⁻¹ᵁ U₂)
    (T : X.Opens) (hT : IsAffineOpen T) (hT₁ : T ≤ U₁) (hT₂ : T ≤ U₂)
    (W : Y.Opens) (hW : IsAffineOpen W)
    (hW₁ : W ≤ V₁) (hW₂ : W ≤ V₂) (hWT : W ≤ f ⁻¹ᵁ T) :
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
        ∃ mW : Γ(E, T) →ₛₗ[
            (Y.presheaf.map (homOfLE hWT).op).hom.comp (f.app T).hom]
            Γ(F, W),
          (∀ s, mW s = (φ.app W) (((Scheme.Modules.pullback f).obj E).presheaf.map
            ((homOfLE hWT).op)
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app T s))) ∧
          ∃ hsW : Submodule.span (Γ(Y, W)) (Set.range mW) = ⊤,
          (affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE hWT).op).hom.comp (f.app T).hom))
              mW hsW ≫
            colimit.ι (projectiveBundleGluingData E).functor ⟨T, hT⟩ =
            affineProjectiveBundle.mapHom
                (CommRingCat.ofHom ((Y.presheaf.map (homOfLE hW₁).op).hom))
                (F.restrictionMap hW₁)
                (Scheme.Modules.span_range_restrictionMap_eq_top F hW hV₁ hW₁) ≫
              affineProjectiveBundle.mapHom
                  (CommRingCat.ofHom
                    ((Y.presheaf.map (homOfLE hV₁U₁).op).hom.comp (f.app U₁).hom))
                  m₁ hs₁ ≫
                colimit.ι (projectiveBundleGluingData E).functor ⟨U₁, hU₁⟩) ∧
          (affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE hWT).op).hom.comp (f.app T).hom))
              mW hsW ≫
            colimit.ι (projectiveBundleGluingData E).functor ⟨T, hT⟩ =
            affineProjectiveBundle.mapHom
                (CommRingCat.ofHom ((Y.presheaf.map (homOfLE hW₂).op).hom))
                (F.restrictionMap hW₂)
                (Scheme.Modules.span_range_restrictionMap_eq_top F hW hV₂ hW₂) ≫
              affineProjectiveBundle.mapHom
                  (CommRingCat.ofHom
                    ((Y.presheaf.map (homOfLE hV₂U₂).op).hom.comp (f.app U₂).hom))
                  m₂ hs₂ ≫
                colimit.ι (projectiveBundleGluingData E).functor ⟨U₂, hU₂⟩) := by
  -- Section maps induced by the pullback unit and `φ`.
  let ρ₁ : Γ(X, U₁) →+* Γ(Y, V₁) := (f.appLE U₁ V₁ hV₁U₁).hom
  let ρ₂ : Γ(X, U₂) →+* Γ(Y, V₂) := (f.appLE U₂ V₂ hV₂U₂).hom
  let ρW : Γ(X, T) →+* Γ(Y, W) := (f.appLE T W hWT).hom
  let α₁ := f.pullbackSectionsLE E U₁ V₁ hV₁U₁
  let α₂ := f.pullbackSectionsLE E U₂ V₂ hV₂U₂
  let αW := f.pullbackSectionsLE E T W hWT
  let m₁ : Γ(E, U₁) →ₛₗ[ρ₁] Γ(F, V₁) :=
    { toFun := fun s => (φ.app V₁) (α₁ s)
      map_add' := fun s t => by
        rw [map_add α₁]
        exact map_add (φ.app V₁).hom (α₁ s) (α₁ t)
      map_smul' := fun r s => by
        rw [map_smulₛₗ α₁, Scheme.Modules.Hom.app_smul] }
  let m₂ : Γ(E, U₂) →ₛₗ[ρ₂] Γ(F, V₂) :=
    { toFun := fun s => (φ.app V₂) (α₂ s)
      map_add' := fun s t => by
        rw [map_add α₂]
        exact map_add (φ.app V₂).hom (α₂ s) (α₂ t)
      map_smul' := fun r s => by
        rw [map_smulₛₗ α₂, Scheme.Modules.Hom.app_smul] }
  let mW : Γ(E, T) →ₛₗ[ρW] Γ(F, W) :=
    { toFun := fun s => (φ.app W) (αW s)
      map_add' := fun s t => by
        rw [map_add αW]
        exact map_add (φ.app W).hom (αW s) (αW t)
      map_smul' := fun r s => by
        rw [map_smulₛₗ αW, Scheme.Modules.Hom.app_smul] }
  -- Each image spans: pulled-back sections are the base change of `Γ(E, ·)`, and `φ` is
  -- surjective on sections over an affine open.
  have span_of_affine
      (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
      (hVU : V ≤ f ⁻¹ᵁ U)
      (m : Γ(E, U) →ₛₗ[(f.appLE U V hVU).hom] Γ(F, V))
      (hm : ∀ s, m s = (φ.app V) (f.pullbackSectionsLE E U V hVU s)) :
      Submodule.span (Γ(Y, V)) (Set.range m) = ⊤ := by
    let _ : Algebra Γ(X, U) Γ(Y, V) := (f.appLE U V hVU).hom.toAlgebra
    obtain ⟨e, he⟩ :=
      HodgeAtoms.affine_restriction_pullback_comparison f E ⟨U, hU⟩ ⟨V, hV⟩ hVU
    have hα : Submodule.span (Γ(Y, V)) (Set.range (f.pullbackSectionsLE E U V hVU)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨t, rfl⟩ := e.surjective x
      refine t.inductionOn ?_ ?_
      · intro b s
        rw [he]
        exact Submodule.smul_mem _ b (Submodule.subset_span ⟨s, rfl⟩)
      · intro t₁ t₂ ht₁ ht₂
        rw [map_add]
        exact add_mem ht₁ ht₂
    let β : Γ((Scheme.Modules.pullback f).obj E, V) →ₗ[Γ(Y, V)] Γ(F, V) :=
      { toFun := φ.app V
        map_add' := fun x y => map_add (φ.app V).hom x y
        map_smul' := fun r x => Scheme.Modules.Hom.app_smul φ r x }
    have hsurj : Function.Surjective β :=
      Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen φ V hV
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ Submodule.span (Γ(Y, V)) (Set.range (f.pullbackSectionsLE E U V hVU)) := by
      rw [hα]
      trivial
    refine Submodule.span_induction
      (fun z hz => ?_) (by rw [LinearMap.map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => ?_) (fun r z _ hmem => ?_) hx
    · obtain ⟨s, rfl⟩ := hz
      exact Submodule.subset_span ⟨s, hm s⟩
    · rw [map_add]
      exact add_mem ha hb
    · rw [map_smul]
      exact Submodule.smul_mem _ r hmem
  have hs₁ : Submodule.span (Γ(Y, V₁)) (Set.range m₁) = ⊤ :=
    span_of_affine U₁ hU₁ V₁ hV₁ hV₁U₁ m₁ (fun _ => rfl)
  have hs₂ : Submodule.span (Γ(Y, V₂)) (Set.range m₂) = ⊤ :=
    span_of_affine U₂ hU₂ V₂ hV₂ hV₂U₂ m₂ (fun _ => rfl)
  have hsW : Submodule.span (Γ(Y, W)) (Set.range mW) = ⊤ :=
    span_of_affine T hT W hW hWT mW (fun _ => rfl)
  -- On the common refinement, the chart maps agree in the target colimit.
  have agree_of_refinement
      (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
      (hVU : V ≤ f ⁻¹ᵁ U) (hTU : T ≤ U) (hWV : W ≤ V)
      (m : Γ(E, U) →ₛₗ[(f.appLE U V hVU).hom] Γ(F, V))
      (hm : ∀ s, m s = (φ.app V) (f.pullbackSectionsLE E U V hVU s))
      (hs : Submodule.span (Γ(Y, V)) (Set.range m) = ⊤) :
      affineProjectiveBundle.mapHom (CommRingCat.ofHom ρW) mW hsW ≫
          colimit.ι (projectiveBundleGluingData E).functor ⟨T, hT⟩ =
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom ((Y.presheaf.map (homOfLE hWV).op).hom))
            (F.restrictionMap hWV)
            (Scheme.Modules.span_range_restrictionMap_eq_top F hW hV hWV) ≫
          affineProjectiveBundle.mapHom (CommRingCat.ofHom (f.appLE U V hVU).hom) m hs ≫
            colimit.ι (projectiveBundleGluingData E).functor ⟨U, hU⟩ := by
    have hWU : W ≤ f ⁻¹ᵁ U := hWV.trans hVU
    let φL : Γ(X, U) ⟶ Γ(X, T) := X.presheaf.map (homOfLE hTU).op
    let ψL : Γ(X, T) ⟶ Γ(Y, W) := CommRingCat.ofHom ρW
    let φR : Γ(X, U) ⟶ Γ(Y, V) := CommRingCat.ofHom (f.appLE U V hVU).hom
    let ψR : Γ(Y, V) ⟶ Γ(Y, W) := CommRingCat.ofHom ((Y.presheaf.map (homOfLE hWV).op).hom)
    have hχ : φL ≫ ψL = φR ≫ ψR := by
      simp only [φL, ψL, φR, ψR, ρW, CommRingCat.ofHom_hom]
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    let χ : Γ(X, U) ⟶ Γ(Y, W) := φL ≫ ψL
    let _ : RingHomCompTriple (X.presheaf.map (homOfLE hTU).op).hom ρW χ.hom := ⟨rfl⟩
    let k : Γ(E, U) →ₛₗ[χ.hom] Γ(F, W) := mW.comp (E.restrictionMap hTU)
    have hk : ∀ s, k s = F.restrictionMap hWV (m s) := by
      intro s
      have hLHS : k s =
          (φ.app W) (f.pullbackSectionsLE E T W hWT (E.presheaf.map (homOfLE hTU).op s)) := rfl
      rw [hLHS, Scheme.Hom.pullbackSectionsLE_map f E U W hWU (homOfLE hTU) hWT, hm s]
      change (φ.app W) (f.pullbackSectionsLE E U W hWU s) =
        F.presheaf.map (homOfLE hWV).op ((φ.app V) (f.pullbackSectionsLE E U V hVU s))
      have hrest : f.pullbackSectionsLE E U W hWU s =
          ((Scheme.Modules.pullback f).obj E).presheaf.map (homOfLE hWV).op
            (f.pullbackSectionsLE E U V hVU s) := by
        rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
        rw [← Functor.map_comp_apply]
        congr 1
      rw [hrest]
      exact PresheafOfModules.naturality_apply φ.val (homOfLE hWV).op _
    have hspan : Submodule.span (Γ(Y, W)) (Set.range k) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y ∈ Submodule.span (Γ(Y, W)) (Set.range mW) := by
        rw [hsW]; trivial
      refine Submodule.span_induction
        (fun z hz => ?_) (Submodule.zero_mem _)
        (fun a b _ _ ha hb => add_mem ha hb)
        (fun r z _ hz => Submodule.smul_mem _ r hz) hy
      obtain ⟨t, rfl⟩ := hz
      have ht : t ∈ Submodule.span (Γ(X, T)) (Set.range (E.restrictionMap hTU)) := by
        rw [Scheme.Modules.span_range_restrictionMap_eq_top E hT hU hTU]
        trivial
      refine Submodule.span_induction
        (fun z hz => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => ?_) (fun r z _ hz => ?_) ht
      · obtain ⟨x, rfl⟩ := hz
        exact Submodule.subset_span ⟨x, rfl⟩
      · rw [map_add]
        exact add_mem ha hb
      · rw [map_smulₛₗ]
        exact Submodule.smul_mem _ (ρW r) hz
    have hmaps :=
      (affineProjectiveBundle.mapHom_eq_comp (φ := φL) (ψ := ψL) (χ := χ) rfl
        (E.restrictionMap hTU) mW k (fun _ => rfl)
        (Scheme.Modules.span_range_restrictionMap_eq_top E hT hU hTU) hsW hspan).symm.trans
      (affineProjectiveBundle.mapHom_eq_comp (φ := φR) (ψ := ψR) (χ := χ) hχ
        m (F.restrictionMap hWV) k hk hs
        (Scheme.Modules.span_range_restrictionMap_eq_top F hW hV hWV) hspan)
    have hle : (⟨T, hT⟩ : X.affineOpens) ≤ ⟨U, hU⟩ := hTU
    have hw :
        affineProjectiveBundle.mapHom φL (E.restrictionMap hTU)
            (Scheme.Modules.span_range_restrictionMap_eq_top E hT hU hTU) ≫
          colimit.ι (projectiveBundleGluingData E).functor ⟨U, hU⟩ =
        colimit.ι (projectiveBundleGluingData E).functor ⟨T, hT⟩ :=
      colimit.w (projectiveBundleGluingData E).functor (homOfLE hle)
    rw [← hw]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ colimit.ι (projectiveBundleGluingData E).functor ⟨U, hU⟩) hmaps).trans
        (Category.assoc _ _ _))
  have agree₁ := agree_of_refinement U₁ hU₁ V₁ hV₁ hV₁U₁ hT₁ hW₁ m₁ (fun _ => rfl) hs₁
  have agree₂ := agree_of_refinement U₂ hU₂ V₂ hV₂ hV₂U₂ hT₂ hW₂ m₂ (fun _ => rfl) hs₂
  refine ⟨m₁, fun s => ?_, ⟨hs₁, ⟨m₂, fun s => ?_, ⟨hs₂,
    ⟨mW, fun s => ?_, ⟨hsW, agree₁, agree₂⟩⟩⟩⟩⟩⟩
  · change (φ.app V₁) (α₁ s) = _
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  · change (φ.app V₂) (α₂ s) = _
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  · change (φ.app W) (αW s) = _
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1
