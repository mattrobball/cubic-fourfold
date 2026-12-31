module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.symmetric_algebra_obstruction
import Hironaka.Scheme.ProjectiveBundle.Affine.Defs

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

/-- Step S (chart section formula over the identity): if `m` is a semilinear
chart map on an affine open `U` satisfying the section specification of
`projectiveBundleMap_chart` for the morphism
`(pullbackId X).hom.app E ≫ p`, then `m` is simply the section map of `p`
over `U`. The identity pullback comparison sends the pullback of a section
along `𝟙 X` back to the section itself, by `pullbackSectionsLE_self` and
`pullbackSections_id`. -/
private theorem projectiveBundleMap_chart_id_apply
    {X : Scheme} {E F : X.Modules}
    [E.IsQuasicoherent] [F.IsQuasicoherent]
    (p : E ⟶ F) (U : X.affineOpens)
    (hle : (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens))
    (m : Γ(E, (U : X.Opens)) →ₛₗ[
        (X.presheaf.map (homOfLE hle).op).hom.comp
          (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom]
        Γ(F, (U : X.Opens)))
    (hm : ∀ s, m s =
      (((Scheme.Modules.pullbackId X).hom.app E ≫ p).app (U : X.Opens))
        (Scheme.Hom.pullbackSectionsLE (𝟙 X) E (U : X.Opens) (U : X.Opens) hle s)) :
    ∀ s, m s = (p.app (U : X.Opens)) s := by
  intro s
  have hself : Scheme.Hom.pullbackSectionsLE (𝟙 X) E (U : X.Opens) (U : X.Opens) hle s
      = Scheme.Hom.pullbackSections (𝟙 X) E (U : X.Opens) s :=
    Scheme.Hom.pullbackSectionsLE_self (𝟙 X) E (U : X.Opens) s
  have hid : (((Scheme.Modules.pullbackId X).hom.app E).app
        ((𝟙 X) ⁻¹ᵁ (U : X.Opens))
      (Scheme.Hom.pullbackSections (𝟙 X) E (U : X.Opens) s)) = s :=
    Scheme.Hom.pullbackSections_id E (U : X.Opens) s
  have hinner : (((Scheme.Modules.pullbackId X).hom.app E).app (U : X.Opens))
      (Scheme.Hom.pullbackSectionsLE (𝟙 X) E (U : X.Opens) (U : X.Opens) hle s) = s := by
    rw [hself]
    exact hid
  rw [hm s]
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  rw [hinner]

universe u

/-- Affine kernel transport for one chart map: if the affine projective-bundle
map induced by `σ` and `m` sends the point `zN` to `zM`, then every element
of the symmetric algebra killed by the induced graded map lies in the
underlying ideal of the homogeneous prime ideal of `zM`. The point map is
`ProjectiveSpectrum.comapFun` of the graded map, so this is
`ProjectiveSpectrum.comapFun_asHomogeneousIdeal` plus the definition of
comap membership. -/
private theorem affineProjectiveBundle_map_kernel_mem
    {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (sigma : R →+* S) (m : M →ₛₗ[sigma] N)
    (hs : Submodule.span S (Set.range m) = ⊤)
    (zN : ProjectiveSpectrum (_root_.SymmetricAlgebra.grading S N))
    (zM : ProjectiveSpectrum (_root_.SymmetricAlgebra.grading R M))
    (hz : affineProjectiveBundle.map sigma m hs zN = zM)
    (a : SymmetricAlgebra R M)
    (ha : SymmetricAlgebra.hironakaGradedMap sigma m a = 0) :
    a ∈ zM.asHomogeneousIdeal.toIdeal := by
  have hg := SymmetricAlgebra.irrelevant_le_map_gradedMap sigma m hs
  have hpt : zM = ProjectiveSpectrum.comapFun
      (SymmetricAlgebra.hironakaGradedMap sigma m) hg zN := hz.symm
  rw [hpt, ProjectiveSpectrum.comapFun_asHomogeneousIdeal, HomogeneousIdeal.mem_iff]
  show SymmetricAlgebra.hironakaGradedMap sigma m a ∈ zN.asHomogeneousIdeal.toIdeal
  rw [ha]
  exact Ideal.zero_mem _

/-- Chart transport over the identity for one quotient `p`: at an affine open
`U`, a point `y` of the projective bundle of `F` lying over `U`, and a chart
point `zE` of `E` mapping to the projective-bundle image of `y`, the chart
semilinear map of `projectiveBundleMap_chart` is the section map of `p`, and
every element of the symmetric algebra of the sections of `E` over `U` killed
by the induced graded map lies in the homogeneous prime ideal of `zE`. The
chart point of `y` is obtained from `preimage_toBase_eq_range_ι`; the kernel
statement follows from `ProjectiveSpectrum.comapFun_asHomogeneousIdeal`
applied to the affine chart map. -/
private theorem projectiveBundleMap_id_chart_kernel_mem
    {X : Scheme} {E F : X.Modules} [E.IsQuasicoherent] [F.IsQuasicoherent]
    (p : E ⟶ F) [Epi p] (U : X.affineOpens)
    (hle : (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens))
    (y : F.projectiveBundle) (hy : F.projectiveBundleπ y ∈ (U : X.Opens))
    (zE : (projectiveBundleGluingData E).functor.obj U)
    (hzE : colimit.ι (projectiveBundleGluingData E).functor U zE =
      projectiveBundleMap (𝟙 X) E F ((Scheme.Modules.pullbackId X).hom.app E ≫ p) y) :
    ∃ m : Γ(E, (U : X.Opens)) →ₛₗ[
        (X.presheaf.map (homOfLE hle).op).hom.comp (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom]
        Γ(F, (U : X.Opens)),
      (∀ s, m s = (p.app (U : X.Opens)) s) ∧
      ∀ a : SymmetricAlgebra Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)),
        SymmetricAlgebra.hironakaGradedMap
            ((X.presheaf.map (homOfLE hle).op).hom.comp
              (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom) m a = 0 →
        a ∈ (show ProjectiveSpectrum
            (_root_.SymmetricAlgebra.grading Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)))
          from zE).asHomogeneousIdeal.toIdeal := by
  have hmem : y ∈ Set.range (colimit.ι (projectiveBundleGluingData F).functor U) := by
    rw [← (projectiveBundleGluingData F).preimage_toBase_eq_range_ι U]
    exact ⟨⟨F.projectiveBundleπ y, hy⟩, rfl⟩
  obtain ⟨zF, hzF⟩ := hmem
  obtain ⟨m, hm, hs, hchart⟩ := projectiveBundleMap_chart (𝟙 X) E F
    ((Scheme.Modules.pullbackId X).hom.app E ≫ p) U U hle
  have hm' : ∀ s, m s = (p.app (U : X.Opens)) s :=
    projectiveBundleMap_chart_id_apply p U hle m hm
  have hιE_inj : Function.Injective
      (colimit.ι (projectiveBundleGluingData E).functor U) := by
    let U₀ : (projectiveBundleGluingData E).cover.I₀ := U
    have hinj : Function.Injective
        ((projectiveBundleGluingData E).cover.f U₀) :=
      ((projectiveBundleGluingData E).cover.f U₀).isOpenEmbedding.injective
    have hUV : (colimit.ι (projectiveBundleGluingData E).functor U) =
        (projectiveBundleGluingData E).cover.f U₀ :=
      (Scheme.Cover.RelativeGluingData.cover_f (projectiveBundleGluingData E) U₀).symm
    rw [← hUV] at hinj
    exact hinj
  have hzFmap : affineProjectiveBundle.mapHom
        (CommRingCat.ofHom
          ((X.presheaf.map (homOfLE hle).op).hom.comp
            (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)) m hs zF = zE := by
    apply hιE_inj
    have h1 : projectiveBundleMap (𝟙 X) E F
          ((Scheme.Modules.pullbackId X).hom.app E ≫ p)
          ((colimit.ι (projectiveBundleGluingData F).functor U) zF) =
        (colimit.ι (projectiveBundleGluingData E).functor U)
          (affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((X.presheaf.map (homOfLE hle).op).hom.comp
                (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)) m hs zF) :=
      congrArg
        (fun f : (projectiveBundleGluingData F).functor.obj U ⟶ E.projectiveBundle => f zF) hchart
    rw [hzF] at h1
    exact h1.symm.trans hzE.symm
  refine ⟨m, hm', fun a ha => ?_⟩
  have hzFmap' : affineProjectiveBundle.map
      ((X.presheaf.map (homOfLE hle).op).hom.comp
        (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom) m hs zF = zE := hzFmap
  exact affineProjectiveBundle_map_kernel_mem _ m hs zF zE hzFmap' a ha

/-- Two split quotient projections from the same quasi-coherent module have
projective-bundle images with empty scheme-theoretic intersection when each
projection vanishes on the other summand. The maps are the existing native
projective-bundle maps, contravariantly induced by the quotient morphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.orthogonal_projective_images_disjoint"]
theorem projectiveBundleMap_id_split_images_disjoint
    {X : Scheme} (E F G : X.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent] [G.IsQuasicoherent]
    (pF : E ⟶ F)
    (pG : E ⟶ G)
    [Epi pF] [Epi pG]
    (iF : F ⟶ E)
    (iG : G ⟶ E)
    (hFF : iF ≫ pF = 𝟙 F) (hGG : iG ≫ pG = 𝟙 G)
    (hFG : iF ≫ pG = 0) (hGF : iG ≫ pF = 0) :
    IsEmpty (↑(CategoryTheory.Limits.pullback
      (projectiveBundleMap (𝟙 X) E F ((Scheme.Modules.pullbackId X).hom.app E ≫ pF))
      (projectiveBundleMap (𝟙 X) E G ((Scheme.Modules.pullbackId X).hom.app E ≫ pG)))) := by
  rw [Scheme.isEmpty_pullback_iff, Set.disjoint_left]
  rintro yE ⟨yF, rfl⟩ ⟨yG, hyG⟩
  have hπF : E.projectiveBundleπ
        (projectiveBundleMap (𝟙 X) E F
          ((Scheme.Modules.pullbackId X).hom.app E ≫ pF) yF)
      = F.projectiveBundleπ yF := by
    rw [← Scheme.Hom.comp_apply,
      projectiveBundleMap_comp_projectiveBundleπ (𝟙 X) E F
        ((Scheme.Modules.pullbackId X).hom.app E ≫ pF)]
    simp
  have hπG : E.projectiveBundleπ
        (projectiveBundleMap (𝟙 X) E G
          ((Scheme.Modules.pullbackId X).hom.app E ≫ pG) yG)
      = G.projectiveBundleπ yG := by
    rw [← Scheme.Hom.comp_apply,
      projectiveBundleMap_comp_projectiveBundleπ (𝟙 X) E G
        ((Scheme.Modules.pullbackId X).hom.app E ≫ pG)]
    simp
  obtain ⟨W, hWaff, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := E.projectiveBundleπ
      (projectiveBundleMap (𝟙 X) E F
        ((Scheme.Modules.pullbackId X).hom.app E ≫ pF) yF)) (U := ⊤) (by simp)
  let U : X.affineOpens := ⟨W, hWaff⟩
  have hle : (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) := le_rfl
  have hmemE : projectiveBundleMap (𝟙 X) E F
        ((Scheme.Modules.pullbackId X).hom.app E ≫ pF) yF ∈
      Set.range (colimit.ι (projectiveBundleGluingData E).functor U) := by
    rw [← (projectiveBundleGluingData E).preimage_toBase_eq_range_ι U]
    exact ⟨⟨E.projectiveBundleπ (projectiveBundleMap (𝟙 X) E F
      ((Scheme.Modules.pullbackId X).hom.app E ≫ pF) yF), hxW⟩, rfl⟩
  obtain ⟨zE, hzE⟩ := hmemE
  have hyF : F.projectiveBundleπ yF ∈ (U : X.Opens) := by
    rw [← hπF]; exact hxW
  have hyG' : G.projectiveBundleπ yG ∈ (U : X.Opens) := by
    rw [← hπG, hyG]; exact hxW
  have hzEG : colimit.ι (projectiveBundleGluingData E).functor U zE =
      projectiveBundleMap (𝟙 X) E G
        ((Scheme.Modules.pullbackId X).hom.app E ≫ pG) yG := by
    rw [hyG]; exact hzE
  obtain ⟨mF, hmF, hkerF⟩ :=
    projectiveBundleMap_id_chart_kernel_mem pF U hle yF hyF zE hzE
  obtain ⟨mG, hmG, hkerG⟩ :=
    projectiveBundleMap_id_chart_kernel_mem pG U hle yG hyG' zE hzEG
  have hFFapp : ∀ yv : Γ(F, (U : X.Opens)),
      (pF.app (U : X.Opens)) ((iF.app (U : X.Opens)) yv) = yv := by
    intro yv
    have h := congrArg (fun t : F ⟶ F => (t.app (U : X.Opens)) yv) hFF
    simpa [Scheme.Modules.Hom.comp_app] using h
  have hFGapp : ∀ yv : Γ(F, (U : X.Opens)),
      (pG.app (U : X.Opens)) ((iF.app (U : X.Opens)) yv) = 0 := by
    intro yv
    have h := congrArg (fun t : F ⟶ G => (t.app (U : X.Opens)) yv) hFG
    simpa [Scheme.Modules.Hom.comp_app] using h
  have hex : ∃ v : Γ(E, (U : X.Opens)),
      SymmetricAlgebra.ι Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)) v ∉
        (show ProjectiveSpectrum
            (_root_.SymmetricAlgebra.grading Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)))
          from zE).asHomogeneousIdeal.toIdeal := by
    by_contra hcon
    push Not at hcon
    apply (show ProjectiveSpectrum
        (_root_.SymmetricAlgebra.grading Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)))
      from zE).not_irrelevant_le
    rw [← toIdeal_le_toIdeal_iff]
    refine le_trans SymmetricAlgebra.irrelevant_le_span_ι ?_
    exact Ideal.span_le.mpr (Set.range_subset_iff.mpr hcon)
  exact HodgeAtoms.orthogonal_symmetricAlgebra_kernel_mem
    ((X.presheaf.map (homOfLE hle).op).hom.comp (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)
    mF mG
    { toFun := fun yv => (iF.app (U : X.Opens)) yv
      map_add' := fun y1 y2 =>
        map_add (ConcreteCategory.hom (iF.app (U : X.Opens))) y1 y2
      map_smul' := fun r yv => Hom.app_smul iF r yv }
    (fun yv => by rw [hmF]; exact hFFapp yv)
    (fun yv => by rw [hmG]; exact hFGapp yv)
    _ hkerF hkerG hex

end AlgebraicGeometry.Scheme.Modules
