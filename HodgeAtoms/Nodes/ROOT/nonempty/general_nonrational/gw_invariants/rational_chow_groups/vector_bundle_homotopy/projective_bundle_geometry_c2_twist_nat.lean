module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_scheme_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.pullback_sections_le_delta_tmul
import Hironaka.Scheme.ProjectiveBundle.Affine.Map
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- `schemeProjectiveBundleTwistIso` is natural under base change `g : T' ⟶ T` and
isomorphisms `eD : g^* D ≅ D'` and `eM : g^* M ≅ M'`. -/
theorem schemeProjectiveBundleTwistIso_naturality
    {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : T.Modules) (D' : T'.Modules) [D.IsQuasicoherent] [D'.IsQuasicoherent]
    (M : InvertibleSheaf T) (M' : InvertibleSheaf T')
    (eD : (Scheme.Modules.pullback g).obj D ≅ D')
    (eM : (Scheme.Modules.pullback g).obj M.obj ≅ M'.obj) :
    let eDM : (Scheme.Modules.pullback g).obj (D ⊗ M.obj) ⟶ D' ⊗ M'.obj :=
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) D M.obj) ≫ (eD.hom ⊗ₘ eM.hom)
    haveI : IsIso eDM := by
      dsimp only [eDM]
      infer_instance
    Scheme.Modules.projectiveBundleMap g (D ⊗ M.obj) (D' ⊗ M'.obj) eDM ≫
        (schemeProjectiveBundleTwistIso T D M).hom =
      (schemeProjectiveBundleTwistIso T' D' M').hom ≫
        Scheme.Modules.projectiveBundleMap g D D' eD.hom := by
  intro eDM
  have hcover_src : ∀ z : (D' ⊗ M'.obj).projectiveBundle,
      ∃ (U : T.affineOpens) (V : T'.affineOpens) (hVU : V.1 ≤ g ⁻¹ᵁ U.1)
        (t : Γ(M.obj, U.1)),
        U.1 ≤ M.obj.nonvanishingLocus t ∧
        z ∈ Set.range (colimit.ι (projectiveBundleGluingData (D' ⊗ M'.obj)).functor V) := by
    intro z
    let y : T' := (D' ⊗ M'.obj).projectiveBundleπ z
    obtain ⟨U₀, triv, hxU₀⟩ := Scheme.Modules.exists_mem_trivialization M.obj (g y)
    obtain ⟨U, hUaff, hgxU, hUU₀⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hxU₀
    obtain ⟨V, hVaff, hyV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp T'.isBasis_affineOpens
        (show y ∈ g ⁻¹ᵁ U from hgxU)
    let t := M.obj.presheaf.map (homOfLE hUU₀).op (Scheme.Modules.trivializationGenerator M.obj triv)
    have ht : U ≤ M.obj.nonvanishingLocus t := by
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact le_inf le_rfl hUU₀
    let D_DM' := projectiveBundleGluingData (D' ⊗ M'.obj)
    have hz : z ∈ D_DM'.toBase ⁻¹' Set.range (T'.directedAffineCover.f ⟨V, hVaff⟩) :=
      ⟨⟨y, hyV⟩, rfl⟩
    rw [D_DM'.preimage_toBase_eq_range_ι ⟨V, hVaff⟩] at hz
    exact ⟨⟨U, hUaff⟩, ⟨V, hVaff⟩, hVU, t, ht, hz⟩
  let Idx := {p : T.affineOpens × T'.affineOpens //
    p.2.1 ≤ g ⁻¹ᵁ p.1.1 ∧ ∃ t : Γ(M.obj, p.1.1), p.1.1 ≤ M.obj.nonvanishingLocus t}
  let D_DM' := projectiveBundleGluingData (D' ⊗ M'.obj)
  let D_DM := projectiveBundleGluingData (D ⊗ M.obj)
  let D_D' := projectiveBundleGluingData D'
  let D_D := projectiveBundleGluingData D
  let 𝒰 : Scheme.OpenCover.{u} (D' ⊗ M'.obj).projectiveBundle :=
    { I₀ := Idx
      X := fun i ↦ (projectiveBundleFunctor (D' ⊗ M'.obj)).obj i.1.2
      f := fun i ↦ colimit.ι D_DM'.functor i.1.2
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun z ↦ ?_, fun i ↦ D_DM'.cover.map_prop i.1.2⟩
        obtain ⟨U, V, hVU, t, ht, hz⟩ := hcover_src z
        exact ⟨⟨(U, V), hVU, ⟨t, ht⟩⟩, hz⟩ }
  apply 𝒰.hom_ext
  intro i
  let U : T.affineOpens := i.1.1
  let V : T'.affineOpens := i.1.2
  have hVU : V.1 ≤ g ⁻¹ᵁ U.1 := i.2.1
  let t : Γ(M.obj, U.1) := Classical.choose i.2.2
  have ht : U.1 ≤ M.obj.nonvanishingLocus t := Classical.choose_spec i.2.2
  let t' : Γ(M'.obj, V.1) := eM.hom.app V.1 (g.pullbackSectionsLE M.obj U.1 V.1 hVU t)
  have ht' : V.1 ≤ M'.obj.nonvanishingLocus t' := by
    have h₁ : M'.obj.nonvanishingLocus t' =
        ((Scheme.Modules.pullback g).obj M.obj).nonvanishingLocus
          (g.pullbackSectionsLE M.obj U.1 V.1 hVU t) :=
      Scheme.Modules.nonvanishingLocus_hom_app eM _
    rw [h₁, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
    exact le_inf le_rfl (hVU.trans (Set.preimage_mono ht))
  have hspan_t : Submodule.span Γ(T, U.1) (Set.range (Scheme.Modules.tmulRight D t)) = ⊤ := by
    have hbij : Function.Bijective (Scheme.Modules.tmulRight D t) :=
      Scheme.Modules.bijective_tmulRight D t fun W j ↦ by
        have h := (Scheme.Modules.le_nonvanishingLocus_iff t (𝟙 U.1)).mp ht W j
        simpa using h
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := hbij.surjective y
    exact Submodule.subset_span ⟨x, rfl⟩
  have hspan_t' : Submodule.span Γ(T', V.1) (Set.range (Scheme.Modules.tmulRight D' t')) = ⊤ := by
    have hbij : Function.Bijective (Scheme.Modules.tmulRight D' t') :=
      Scheme.Modules.bijective_tmulRight D' t' fun W j ↦ by
        have h := (Scheme.Modules.le_nonvanishingLocus_iff t' (𝟙 V.1)).mp ht' W j
        simpa using h
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := hbij.surjective y
    exact Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨mDM, hmDM, hsDM, hchartDM⟩ :=
    Scheme.Modules.projectiveBundleMap_chart g (D ⊗ M.obj) (D' ⊗ M'.obj) eDM U V hVU
  obtain ⟨mD, hmD, hsD, hchartD⟩ :=
    Scheme.Modules.projectiveBundleMap_chart g D D' eD.hom U V hVU
  let φ : Γ(T, U.1) ⟶ Γ(T', V.1) :=
    CommRingCat.ofHom ((T'.presheaf.map (homOfLE hVU).op).hom.comp (g.app U.1).hom)
  let k : Γ(D, U.1) →ₛₗ[φ.hom] Γ(D' ⊗ M'.obj, V.1) :=
    (Scheme.Modules.tmulRight D' t').comp mD
  have hspan_k : Submodule.span Γ(T', V.1) (Set.range k) = ⊤ := by
    have hsurj : Function.Surjective (Scheme.Modules.tmulRight D' t') :=
      (Scheme.Modules.bijective_tmulRight D' t' fun W j ↦ by
        have h := (Scheme.Modules.le_nonvanishingLocus_iff t' (𝟙 V.1)).mp ht' W j
        simpa using h).surjective
    rw [show Set.range k = Scheme.Modules.tmulRight D' t' '' Set.range mD by
      ext y; simp [k, Set.mem_image, Set.mem_range]]
    rw [← Submodule.map_span, hsD, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
  have hk_eq : ∀ s : Γ(D, U.1), k s = mDM (Scheme.Modules.tmulRight D t s) := by
    intro s
    rw [hmDM, show k s = Scheme.Modules.tmulRight D' t' (mD s) from rfl, hmD]
    dsimp only [eDM, t']
    rw [show ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) D M.obj ≫ (eD.hom ⊗ₘ eM.hom)).app V.1)
          (g.pullbackSectionsLE (D ⊗ M.obj) U.1 V.1 hVU (Scheme.Modules.tmulRight D t s)) =
        (eD.hom ⊗ₘ eM.hom).app V.1
          ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) D M.obj).app V.1
            (g.pullbackSectionsLE (D ⊗ M.obj) U.1 V.1 hVU (Scheme.Modules.tmulRight D t s))) from rfl]
    rw [Scheme.Modules.tmulRight_apply D t s]
    rw [HodgeAtoms.pullbackSectionsLE_delta_tmul g D M.obj U.1 V.1 hVU s t]
    rw [Scheme.Modules.tmulRight_apply D' _ _]
    exact congrArg (fun f => f (g.pullbackSectionsLE D U.1 V.1 hVU s ⊗ₜ
      g.pullbackSectionsLE M.obj U.1 V.1 hVU t))
      (congrArg ModuleCat.Hom.hom
        (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor V.1) eD.hom eM.hom))
  have h1 : colimit.ι D_DM'.functor V ≫
      (Scheme.Modules.projectiveBundleMap g (D ⊗ M.obj) (D' ⊗ M'.obj) eDM ≫
        (schemeProjectiveBundleTwistIso T D M).hom) =
      affineProjectiveBundle.mapHom φ k hspan_k ≫ colimit.ι D_D.functor U :=
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (schemeProjectiveBundleTwistIso T D M).hom) hchartDM).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (affineProjectiveBundle.mapHom φ mDM hsDM ≫ ·)
      (schemeProjectiveBundleTwistIso_chart T D M U t ht hspan_t)).trans <|
    (Category.assoc _ _ _).symm.trans <|
    congrArg (· ≫ colimit.ι D_D.functor U)
      (affineProjectiveBundle.mapHom_eq_comp (Category.id_comp φ).symm
        (Scheme.Modules.tmulRight D t) mDM k hk_eq hspan_t hsDM hspan_k).symm
  have h2 : colimit.ι D_DM'.functor V ≫
      ((schemeProjectiveBundleTwistIso T' D' M').hom ≫
        Scheme.Modules.projectiveBundleMap g D D' eD.hom) =
      affineProjectiveBundle.mapHom φ k hspan_k ≫ colimit.ι D_D.functor U :=
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ Scheme.Modules.projectiveBundleMap g D D' eD.hom)
      (schemeProjectiveBundleTwistIso_chart T' D' M' V t' ht' hspan_t')).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (affineProjectiveBundle.mapHom (𝟙 Γ(T', V.1))
      (Scheme.Modules.tmulRight D' t') hspan_t' ≫ ·) hchartD).trans <|
    (Category.assoc _ _ _).symm.trans <|
    congrArg (· ≫ colimit.ι D_D.functor U)
      (affineProjectiveBundle.mapHom_eq_comp (Category.comp_id φ).symm
        mD (Scheme.Modules.tmulRight D' t') k (fun _ ↦ rfl) hsD hspan_t' hspan_k).symm
  exact h1.trans h2.symm

end HodgeAtoms.Stack
