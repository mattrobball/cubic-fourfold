module

public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.global_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1
import Mathlib.RingTheory.Etale.Basic

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-!
This proposition refines the existing projective-bundle base-change comparison.
The certified provider gives an isomorphism over `Y`; this interface singles
out the comparison induced by the given module isomorphism on every affine
projective-bundle chart.  It introduces no new projective-bundle carrier or map
data.  The local semilinear maps are the pullback restriction followed by the
inverse of the given module isomorphism.
-/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.canonical_projective_basechange"]
theorem existsUnique_projectiveBundleBaseChange_chartCanonical
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent]
    (G : Y.Modules)
    (φ : G ≅ (Scheme.Modules.pullback f).obj F) :
    ∃ hG : G.IsQuasicoherent,
      ∃! e : @Scheme.Modules.projectiveBundle Y G hG ≅
          pullback F.projectiveBundleπ f,
        e.hom ≫ pullback.snd F.projectiveBundleπ f =
            @Scheme.Modules.projectiveBundleπ Y G hG ∧
        (∀ (U : X.affineOpens) (V : Y.affineOpens)
            (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
          ∃ sectionMap : Γ(F, (U : X.Opens)) →ₛₗ[
              (Y.presheaf.map (homOfLE hVU).op).hom.comp
                (f.app (U : X.Opens)).hom]
              Γ(G, (V : Y.Opens)),
            (∀ s, sectionMap s =
              (φ.inv.app (V : Y.Opens))
                (((Scheme.Modules.pullback f).obj F).presheaf.map
                  (homOfLE hVU).op
                  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app
                    (U : X.Opens) s))) ∧
            ∃ hspan : Submodule.span (Γ(Y, (V : Y.Opens)))
                (Set.range sectionMap) = ⊤,
              colimit.ι (projectiveBundleGluingData G).functor V ≫
                  e.hom ≫ pullback.fst F.projectiveBundleπ f =
                affineProjectiveBundle.mapHom
                  (CommRingCat.ofHom
                    ((Y.presheaf.map (homOfLE hVU).op).hom.comp
                      (f.app (U : X.Opens)).hom))
                  sectionMap hspan ≫
                colimit.ι (projectiveBundleGluingData F).functor U) := by
  have hG : G.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso φ.symm inferInstance
  refine ⟨hG, ?_⟩
  have := hG
  have chartData : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      ∃ m : Γ(F, (U : X.Opens)) →ₛₗ[
          (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
          Γ(G, (V : Y.Opens)),
        (∀ s, m s = (φ.inv.app (V : Y.Opens))
          (((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE hVU).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app
              (U : X.Opens) s))) ∧
        Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range m) = ⊤ := by
    intro U V hVU
    obtain ⟨m₁, hm₁, hs₁, -⟩ :=
      Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1.projectiveBundle_map_affine_refinements_agree
        f F G φ.inv U U U.2 U.2 V V V.2 V.2 hVU hVU
        U U.2 le_rfl le_rfl V V.2 le_rfl le_rfl hVU
    exact ⟨m₁, hm₁, hs₁⟩
  choose chartMap chartMap_spec chartMap_span using chartData
  have hOverlap : ∀ (U₁ U₂ : X.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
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
            colimit.ι (projectiveBundleGluingData F).functor ⟨U₁, hU₁⟩) =
        pullback.snd
            (colimit.ι (projectiveBundleGluingData G).functor ⟨V₁, hV₁⟩)
            (colimit.ι (projectiveBundleGluingData G).functor ⟨V₂, hV₂⟩) ≫
          (affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE hV₂U₂).op).hom.comp (f.app U₂).hom))
              (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂) hspan₂ ≫
            colimit.ι (projectiveBundleGluingData F).functor ⟨U₂, hU₂⟩) := by
    intro U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    obtain ⟨m₁, hm₁, hs₁, m₂, hm₂, hs₂, heq⟩ :=
      Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.projectiveBundle_map_agrees_on_overlaps
        f F G φ.inv U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    obtain rfl : m₁ = chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ :=
      LinearMap.ext fun s => (hm₁ s).trans (chartMap_spec ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s).symm
    obtain rfl : m₂ = chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ :=
      LinearMap.ext fun s => (hm₂ s).trans (chartMap_spec ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s).symm
    exact ⟨hs₁, hs₂, heq⟩
  obtain ⟨g, ⟨hgπ, hgchart⟩, hguniq⟩ :=
    Scheme.Modules.existsUnique_projectiveBundleMap_canonical f F G φ.inv chartMap
      chartMap_spec hOverlap
  have hconv : ∀ {Z : Scheme.{u}} (M : Z.Modules) [M.IsQuasicoherent] (W : Z.affineOpens),
      IsPullback (affineProjectiveBundle.π Γ(Z, (W : Z.Opens)) Γ(M, (W : Z.Opens)))
        (colimit.ι (projectiveBundleGluingData M).functor W)
        (IsAffineOpen.fromSpec (U := (W : Z.Opens)) W.2) M.projectiveBundleπ := by
    intro Z M _ W
    have hW : IsAffineOpen (W : Z.Opens) := W.2
    refine IsPullback.of_iso
      ((projectiveBundleGluingData M).isPullback_natTrans_ι_toBase W)
      (Iso.refl _) hW.isoSpec (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change (affineProjectiveBundle.π _ _ ≫ hW.isoSpec.inv) ≫ hW.isoSpec.hom = 𝟙 _ ≫ _
      simp
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change (W : Z.Opens).ι ≫ 𝟙 _ = hW.isoSpec.hom ≫ hW.fromSpec
      rw [hW.isoSpec_hom_fromSpec, Category.comp_id]
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hext : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
      (T : Type u) [AddCommGroup T] [Module Γ(Y, (V : Y.Opens)) T]
      (k : Γ(F, (U : X.Opens)) →ₛₗ[(CommRingCat.ofHom
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)).hom] T),
      ∃ k' : Γ(G, (V : Y.Opens)) →ₗ[Γ(Y, (V : Y.Opens))] T,
        ∀ x, k' (chartMap U V hVU x) = k x := by
    intro U V hVU T _ _ k
    let _ : Algebra Γ(X, (U : X.Opens)) Γ(Y, (V : Y.Opens)) :=
      (f.appLE (U : X.Opens) (V : Y.Opens) hVU).hom.toAlgebra
    let _ : Module Γ(X, (U : X.Opens)) Γ((Scheme.Modules.pullback f).obj F, (V : Y.Opens)) :=
      Module.compHom _ (algebraMap Γ(X, (U : X.Opens)) Γ(Y, (V : Y.Opens)))
    have : IsScalarTower Γ(X, (U : X.Opens)) Γ(Y, (V : Y.Opens))
        Γ((Scheme.Modules.pullback f).obj F, (V : Y.Opens)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let _ : Module Γ(X, (U : X.Opens)) T :=
      Module.compHom T (algebraMap Γ(X, (U : X.Opens)) Γ(Y, (V : Y.Opens)))
    have : IsScalarTower Γ(X, (U : X.Opens)) Γ(Y, (V : Y.Opens)) T :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let p : Γ(F, (U : X.Opens)) →ₗ[Γ(X, (U : X.Opens))]
        Γ((Scheme.Modules.pullback f).obj F, (V : Y.Opens)) :=
      { toFun := f.pullbackSectionsLE F (U : X.Opens) (V : Y.Opens) hVU
        map_add' := map_add _
        map_smul' := fun r s => (f.pullbackSectionsLE F (U : X.Opens) (V : Y.Opens) hVU).map_smulₛₗ r s }
    have hp : IsBaseChange Γ(Y, (V : Y.Opens)) p :=
      Scheme.Hom.isBaseChange_pullbackSectionsLE f F U.2 V.2 hVU (fun _ => rfl) p (fun _ => rfl)
    let k₀ : Γ(F, (U : X.Opens)) →ₗ[Γ(X, (U : X.Opens))] T :=
      { toFun := k
        map_add' := map_add k
        map_smul' := fun r s => k.map_smulₛₗ r s }
    let θ : Γ(G, (V : Y.Opens)) →ₗ[Γ(Y, (V : Y.Opens))]
        Γ((Scheme.Modules.pullback f).obj F, (V : Y.Opens)) :=
      { toFun := φ.hom.app (V : Y.Opens)
        map_add' := map_add _
        map_smul' := fun r x => Scheme.Modules.Hom.app_smul φ.hom r x }
    refine ⟨(hp.lift k₀).comp θ, fun x => ?_⟩
    have hinv : ∀ y, φ.hom.app (V : Y.Opens) (φ.inv.app (V : Y.Opens) y) = y := by
      intro y
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, φ.inv_hom_id]
      simp
    change hp.lift k₀ (φ.hom.app (V : Y.Opens) (chartMap U V hVU x)) = k x
    have hpx : p x = ((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE hVU).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app (U : X.Opens) x) := by
      change f.pullbackSectionsLE F (U : X.Opens) (V : Y.Opens) hVU x = _
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    rw [chartMap_spec, hinv]
    exact (congrArg (hp.lift k₀) hpx.symm).trans (hp.lift_eq k₀ x)
  have hchart : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      IsPullback (affineProjectiveBundle.π Γ(Y, (V : Y.Opens)) Γ(G, (V : Y.Opens)))
        (colimit.ι (projectiveBundleGluingData G).functor V ≫ g)
        (IsAffineOpen.fromSpec (U := (V : Y.Opens)) V.2 ≫ f) F.projectiveBundleπ := by
    intro U V hVU
    obtain ⟨hspan, hc⟩ := hgchart U V hVU
    have hc' : colimit.ι (projectiveBundleGluingData G).functor V ≫ g =
        affineProjectiveBundle.mapHom
          (CommRingCat.ofHom ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
          (chartMap U V hVU) hspan ≫ colimit.ι (projectiveBundleGluingData F).functor U := hc
    have h1 := affineProjectiveBundle.isPullback_mapHom
      (CommRingCat.ofHom ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
      (chartMap U V hVU) hspan (hext U V hVU)
    have h3 := h1.paste_vert (hconv F U)
    have hw : Spec.map (CommRingCat.ofHom
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)) ≫
          IsAffineOpen.fromSpec (U := (U : X.Opens)) U.2 =
        IsAffineOpen.fromSpec (U := (V : Y.Opens)) V.2 ≫ f :=
      IsAffineOpen.SpecMap_appLE_fromSpec f U.2 V.2 hVU
    rw [hw] at h3
    exact cast (congrArg (fun t : affineProjectiveBundle Γ(Y, (V : Y.Opens)) Γ(G, (V : Y.Opens)) ⟶
        F.projectiveBundle => IsPullback
          (affineProjectiveBundle.π Γ(Y, (V : Y.Opens)) Γ(G, (V : Y.Opens))) t
          (IsAffineOpen.fromSpec (U := (V : Y.Opens)) V.2 ≫ f) F.projectiveBundleπ) hc'.symm) h3
  have hcart : IsPullback G.projectiveBundleπ g f F.projectiveBundleπ := by
    let J := {p : X.affineOpens × Y.affineOpens // (p.2 : Y.Opens) ≤ f ⁻¹ᵁ (p.1 : X.Opens)}
    let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers J
      (fun p => Spec Γ(Y, (p.1.2 : Y.Opens)))
      (fun p => IsAffineOpen.fromSpec (U := (p.1.2 : Y.Opens)) p.1.2.2)
      (by
        intro y
        obtain ⟨U₀, hU₀, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := f y)
          (U := (⊤ : X.Opens)) trivial
        obtain ⟨V₀, hV₀, hyV, hsub⟩ := exists_isAffineOpen_mem_and_subset (x := y)
          (U := f ⁻¹ᵁ U₀) hy
        have hr : y ∈ Set.range hV₀.fromSpec := by
          rw [hV₀.range_fromSpec]
          exact hyV
        obtain ⟨z, hz⟩ := hr
        exact ⟨⟨(⟨U₀, hU₀⟩, ⟨V₀, hV₀⟩), hsub⟩, z, hz⟩)
      (fun p => by
        have hp : IsAffineOpen (p.1.2 : Y.Opens) := p.1.2.2
        change IsOpenImmersion hp.fromSpec
        rw [← hp.isoSpec_inv_ι]
        infer_instance)
    refine Scheme.isPullback_of_openCover G.projectiveBundleπ g f F.projectiveBundleπ 𝒰 ?_
    rintro ⟨⟨U, V⟩, hVU⟩
    have hG' := (hconv G V).flip
    refine (hchart U V hVU).of_iso hG'.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans hG'.isoPullback_hom_snd.symm
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [← Category.assoc]
      exact congrArg (· ≫ g) hG'.isoPullback_hom_fst.symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨hcart.flip.isoPullback, ⟨hcart.flip.isoPullback_hom_snd, ?_⟩, ?_⟩
  · intro U V hVU
    obtain ⟨hspan, hc⟩ := hgchart U V hVU
    refine ⟨chartMap U V hVU, chartMap_spec U V hVU, hspan, ?_⟩
    exact (congrArg (fun t => colimit.ι (projectiveBundleGluingData G).functor V ≫ t)
      hcart.flip.isoPullback_hom_fst).trans hc
  · rintro e' ⟨he'π, he'chart⟩
    have hfst : e'.hom ≫ pullback.fst F.projectiveBundleπ f = g := by
      apply hguniq
      refine ⟨?_, ?_⟩
      · rw [Category.assoc, pullback.condition, ← Category.assoc, he'π]
      · intro U V hVU
        obtain ⟨m, hm, hspan, hc⟩ := he'chart U V hVU
        obtain rfl : m = chartMap U V hVU :=
          LinearMap.ext fun s => (hm s).trans (chartMap_spec U V hVU s).symm
        exact ⟨hspan, hc⟩
    apply Iso.ext
    apply pullback.hom_ext
    · rw [hfst, hcart.flip.isoPullback_hom_fst]
    · rw [he'π, hcart.flip.isoPullback_hom_snd]

end HodgeAtoms

end
