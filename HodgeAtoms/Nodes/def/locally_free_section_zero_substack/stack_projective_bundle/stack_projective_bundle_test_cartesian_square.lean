module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

variable {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- For an isomorphism of quasi-coherent modules, the canonical projective-bundle map
of its underlying arrow is cartesian over the base map. -/
@[blueprint "projective_bundle_map_of_iso_is_pullback"]
theorem projectiveBundleMap_ofIso_isPullback {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : T.Modules) (D' : T'.Modules) [D.IsQuasicoherent] [D'.IsQuasicoherent]
    (e : (Scheme.Modules.pullback g).obj D ≅ D') :
    IsPullback (Scheme.Modules.projectiveBundleMap g D D' e.hom)
      D'.projectiveBundleπ D.projectiveBundleπ g := by
  -- Rebuild the chart data of the projective-bundle map from the affine refinements
  -- child lemma, so that the global-map child applies.
  have chartData : ∀ (U : T.affineOpens) (V : T'.affineOpens)
      (hVU : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)),
      ∃ chartMap : Γ(D, (U : T.Opens)) →ₛₗ[
          (T'.presheaf.map (homOfLE hVU).op).hom.comp (g.app (U : T.Opens)).hom]
          Γ(D', (V : T'.Opens)),
        (∀ s, chartMap s =
          (e.hom.app (V : T'.Opens)) (((Scheme.Modules.pullback g).obj D).presheaf.map
            (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).app
              (U : T.Opens) s))) ∧
        Submodule.span (Γ(T', (V : T'.Opens))) (Set.range chartMap) = ⊤ := by
    intro U V hVU
    obtain ⟨m₁, hm₁, hs₁, -⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap.child1.projectiveBundle_map_affine_refinements_agree
        g D D' e.hom U U U.2 U.2 V V V.2 V.2 hVU hVU
        U U.2 le_rfl le_rfl V V.2 le_rfl le_rfl hVU
    exact ⟨m₁, hm₁, hs₁⟩
  let chartMap : ∀ (U : T.affineOpens) (V : T'.affineOpens)
      (hVU : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)),
      Γ(D, (U : T.Opens)) →ₛₗ[
        (T'.presheaf.map (homOfLE hVU).op).hom.comp (g.app (U : T.Opens)).hom]
        Γ(D', (V : T'.Opens)) := fun U V hVU => Classical.choose (chartData U V hVU)
  have chartMap_spec : ∀ (U : T.affineOpens) (V : T'.affineOpens)
      (hVU : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)) (s : Γ(D, (U : T.Opens))),
      chartMap U V hVU s =
        (e.hom.app (V : T'.Opens)) (((Scheme.Modules.pullback g).obj D).presheaf.map
          (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).app
            (U : T.Opens) s)) := by
    intro U V hVU s
    exact (Classical.choose_spec (chartData U V hVU)).1 s
  have chartMap_agrees_on_overlaps :
      ∀ (U₁ U₂ : T.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
        (V₁ V₂ : T'.Opens) (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
        (hV₁U₁ : V₁ ≤ g ⁻¹ᵁ U₁) (hV₂U₂ : V₂ ≤ g ⁻¹ᵁ U₂),
        ∃ hspan₁ : Submodule.span (Γ(T', V₁))
            (Set.range (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤,
        ∃ hspan₂ : Submodule.span (Γ(T', V₂))
            (Set.range (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤,
          pullback.fst
              (colimit.ι (projectiveBundleGluingData D').functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData D').functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((T'.presheaf.map (homOfLE hV₁U₁).op).hom.comp (g.app U₁).hom))
                (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁) hspan₁ ≫
              colimit.ι (projectiveBundleGluingData D).functor ⟨U₁, hU₁⟩) =
          pullback.snd
              (colimit.ι (projectiveBundleGluingData D').functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData D').functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((T'.presheaf.map (homOfLE hV₂U₂).op).hom.comp (g.app U₂).hom))
                (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂) hspan₂ ≫
              colimit.ι (projectiveBundleGluingData D).functor ⟨U₂, hU₂⟩) := by
    intro U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    obtain ⟨m₁, hm₁, hs₁, m₂, hm₂, hs₂, heq⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.projectiveBundle_map_agrees_on_overlaps
        g D D' e.hom U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    have hEq₁ : m₁ = chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ := by
      ext s
      calc
        m₁ s = (e.hom.app V₁) (((Scheme.Modules.pullback g).obj D).presheaf.map
            (homOfLE hV₁U₁).op (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).app U₁ s)) := hm₁ s
        _ = chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s := (chartMap_spec ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s).symm
    have hEq₂ : m₂ = chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ := by
      ext s
      calc
        m₂ s = (e.hom.app V₂) (((Scheme.Modules.pullback g).obj D).presheaf.map
            (homOfLE hV₂U₂).op (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).app U₂ s)) := hm₂ s
        _ = chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s := (chartMap_spec ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s).symm
    have hsMap₁ : Submodule.span (Γ(T', V₁))
        (Set.range (chartMap ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤ := by
      simpa only [hEq₁] using hs₁
    have hsMap₂ : Submodule.span (Γ(T', V₂))
        (Set.range (chartMap ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤ := by
      simpa only [hEq₂] using hs₂
    exact ⟨hsMap₁, hsMap₂, by simpa only [hEq₁, hEq₂] using heq⟩
  -- The glued map supplied by the global-map child.
  obtain ⟨g₀, ⟨hgπ₀, hgchart₀⟩, hguniq₀⟩ :=
    Scheme.Modules.existsUnique_projectiveBundleMap_canonical g D D' e.hom chartMap
      chartMap_spec chartMap_agrees_on_overlaps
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
  have hext : ∀ (U : T.affineOpens) (V : T'.affineOpens)
      (hVU : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens))
      (S : Type u) [AddCommGroup S] [Module Γ(T', (V : T'.Opens)) S]
      (k : Γ(D, (U : T.Opens)) →ₛₗ[(CommRingCat.ofHom
        ((T'.presheaf.map (homOfLE hVU).op).hom.comp (g.app (U : T.Opens)).hom)).hom] S),
      ∃ k' : Γ(D', (V : T'.Opens)) →ₗ[Γ(T', (V : T'.Opens))] S,
        ∀ x, k' (chartMap U V hVU x) = k x := by
    intro U V hVU S _ _ k
    let _ : Algebra Γ(T, (U : T.Opens)) Γ(T', (V : T'.Opens)) :=
      (g.appLE (U : T.Opens) (V : T'.Opens) hVU).hom.toAlgebra
    let _ : Module Γ(T, (U : T.Opens)) Γ((Scheme.Modules.pullback g).obj D, (V : T'.Opens)) :=
      Module.compHom _ (algebraMap Γ(T, (U : T.Opens)) Γ(T', (V : T'.Opens)))
    have : IsScalarTower Γ(T, (U : T.Opens)) Γ(T', (V : T'.Opens))
        Γ((Scheme.Modules.pullback g).obj D, (V : T'.Opens)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let _ : Module Γ(T, (U : T.Opens)) S :=
      Module.compHom S (algebraMap Γ(T, (U : T.Opens)) Γ(T', (V : T'.Opens)))
    have : IsScalarTower Γ(T, (U : T.Opens)) Γ(T', (V : T'.Opens)) S :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let p : Γ(D, (U : T.Opens)) →ₗ[Γ(T, (U : T.Opens))]
        Γ((Scheme.Modules.pullback g).obj D, (V : T'.Opens)) :=
      { toFun := g.pullbackSectionsLE D (U : T.Opens) (V : T'.Opens) hVU
        map_add' := map_add _
        map_smul' := fun r s => (g.pullbackSectionsLE D (U : T.Opens) (V : T'.Opens) hVU).map_smulₛₗ r s }
    have hp : IsBaseChange Γ(T', (V : T'.Opens)) p :=
      Scheme.Hom.isBaseChange_pullbackSectionsLE g D U.2 V.2 hVU (fun _ => rfl) p (fun _ => rfl)
    let k₀ : Γ(D, (U : T.Opens)) →ₗ[Γ(T, (U : T.Opens))] S :=
      { toFun := k
        map_add' := map_add k
        map_smul' := fun r s => k.map_smulₛₗ r s }
    let θ : Γ(D', (V : T'.Opens)) →ₗ[Γ(T', (V : T'.Opens))]
        Γ((Scheme.Modules.pullback g).obj D, (V : T'.Opens)) :=
      { toFun := e.inv.app (V : T'.Opens)
        map_add' := map_add _
        map_smul' := fun r x => Scheme.Modules.Hom.app_smul e.inv r x }
    refine ⟨(hp.lift k₀).comp θ, fun x => ?_⟩
    have hinv : ∀ y, e.inv.app (V : T'.Opens) (e.hom.app (V : T'.Opens) y) = y := by
      intro y
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id]
      simp
    change hp.lift k₀ (e.inv.app (V : T'.Opens) (chartMap U V hVU x)) = k x
    have hpx : p x = ((Scheme.Modules.pullback g).obj D).presheaf.map (homOfLE hVU).op
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).app (U : T.Opens) x) := by
      change g.pullbackSectionsLE D (U : T.Opens) (V : T'.Opens) hVU x = _
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    rw [chartMap_spec, hinv]
    exact (congrArg (hp.lift k₀) hpx.symm).trans (hp.lift_eq k₀ x)
  have hchart : ∀ (U : T.affineOpens) (V : T'.affineOpens)
      (hVU : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)),
      IsPullback (affineProjectiveBundle.π Γ(T', (V : T'.Opens)) Γ(D', (V : T'.Opens)))
        (colimit.ι (projectiveBundleGluingData D').functor V ≫ g₀)
        (IsAffineOpen.fromSpec (U := (V : T'.Opens)) V.2 ≫ g) D.projectiveBundleπ := by
    intro U V hVU
    obtain ⟨hspan, hc⟩ := hgchart₀ U V hVU
    have hc' : colimit.ι (projectiveBundleGluingData D').functor V ≫ g₀ =
        affineProjectiveBundle.mapHom
          (CommRingCat.ofHom ((T'.presheaf.map (homOfLE hVU).op).hom.comp (g.app (U : T.Opens)).hom))
          (chartMap U V hVU) hspan ≫ colimit.ι (projectiveBundleGluingData D).functor U := hc
    have h1 := affineProjectiveBundle.isPullback_mapHom
      (CommRingCat.ofHom ((T'.presheaf.map (homOfLE hVU).op).hom.comp (g.app (U : T.Opens)).hom))
      (chartMap U V hVU) hspan (hext U V hVU)
    have h3 := h1.paste_vert (hconv D U)
    have hw : Spec.map (CommRingCat.ofHom
        ((T'.presheaf.map (homOfLE hVU).op).hom.comp (g.app (U : T.Opens)).hom)) ≫
          IsAffineOpen.fromSpec (U := (U : T.Opens)) U.2 =
        IsAffineOpen.fromSpec (U := (V : T'.Opens)) V.2 ≫ g :=
      IsAffineOpen.SpecMap_appLE_fromSpec g U.2 V.2 hVU
    rw [hw] at h3
    exact cast (congrArg (fun t : affineProjectiveBundle Γ(T', (V : T'.Opens)) Γ(D', (V : T'.Opens)) ⟶
        D.projectiveBundle => IsPullback
          (affineProjectiveBundle.π Γ(T', (V : T'.Opens)) Γ(D', (V : T'.Opens))) t
          (IsAffineOpen.fromSpec (U := (V : T'.Opens)) V.2 ≫ g) D.projectiveBundleπ) hc'.symm) h3
  have hcart : IsPullback D'.projectiveBundleπ g₀ g D.projectiveBundleπ := by
    let J := {p : T.affineOpens × T'.affineOpens // (p.2 : T'.Opens) ≤ g ⁻¹ᵁ (p.1 : T.Opens)}
    let 𝒰 : T'.OpenCover := Scheme.Cover.mkOfCovers J
      (fun p => Spec Γ(T', (p.1.2 : T'.Opens)))
      (fun p => IsAffineOpen.fromSpec (U := (p.1.2 : T'.Opens)) p.1.2.2)
      (by
        intro y
        obtain ⟨U₀, hU₀, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := g y)
          (U := (⊤ : T.Opens)) trivial
        obtain ⟨V₀, hV₀, hyV, hsub⟩ := exists_isAffineOpen_mem_and_subset (x := y)
          (U := g ⁻¹ᵁ U₀) hy
        have hr : y ∈ Set.range hV₀.fromSpec := by
          rw [hV₀.range_fromSpec]
          exact hyV
        obtain ⟨z, hz⟩ := hr
        exact ⟨⟨(⟨U₀, hU₀⟩, ⟨V₀, hV₀⟩), hsub⟩, z, hz⟩)
      (fun p => by
        have hp : IsAffineOpen (p.1.2 : T'.Opens) := p.1.2.2
        change IsOpenImmersion hp.fromSpec
        rw [← hp.isoSpec_inv_ι]
        infer_instance)
    refine Scheme.isPullback_of_openCover D'.projectiveBundleπ g₀ g D.projectiveBundleπ 𝒰 ?_
    rintro ⟨⟨U, V⟩, hVU⟩
    have hG' := (hconv D' V).flip
    refine (hchart U V hVU).of_iso hG'.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans hG'.isoPullback_hom_snd.symm
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [← Category.assoc]
      exact congrArg (· ≫ g₀) hG'.isoPullback_hom_fst.symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  -- Identify the glued map with the projective-bundle map via the uniqueness part
  -- of the global-map child.  After unfolding the definition, the two agree
  -- definitionally on the side conditions, so the ∃! uniqueness applies.
  have hbase : Scheme.Modules.projectiveBundleMap g D D' e.hom ≫ D.projectiveBundleπ =
      D'.projectiveBundleπ ≫ g := by
    unfold Scheme.Modules.projectiveBundleMap
    dsimp only
    exact (Classical.choose_spec (ExistsUnique.exists
      (Scheme.Modules.existsUnique_projectiveBundleMap_canonical g D D' e.hom chartMap
        chartMap_spec chartMap_agrees_on_overlaps))).1
  have hchartFun : ∀ (U : T.affineOpens) (V : T'.affineOpens)
      (hVU : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)),
      ∃ hspan, colimit.ι (projectiveBundleGluingData D').functor V ≫
          Scheme.Modules.projectiveBundleMap g D D' e.hom =
        affineProjectiveBundle.mapHom
          (CommRingCat.ofHom
            ((T'.presheaf.map (homOfLE hVU).op).hom.comp (g.app (U : T.Opens)).hom))
          (chartMap U V hVU) hspan ≫
        colimit.ι (projectiveBundleGluingData D).functor U := by
    intro U V hVU
    unfold Scheme.Modules.projectiveBundleMap
    dsimp only
    exact (Classical.choose_spec (ExistsUnique.exists
      (Scheme.Modules.existsUnique_projectiveBundleMap_canonical g D D' e.hom chartMap
        chartMap_spec chartMap_agrees_on_overlaps))).2 U V hVU
  have hEq : Scheme.Modules.projectiveBundleMap g D D' e.hom = g₀ :=
    hguniq₀ _ ⟨hbase, hchartFun⟩
  rw [← hEq] at hcart
  exact hcart.flip



end HodgeAtoms.Stack
