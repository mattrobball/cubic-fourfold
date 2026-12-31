module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_scheme_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- When `M` has a global trivialization `trivM : 𝟙_ T.Modules ≅ M.obj`, the twisting
isomorphism `schemeProjectiveBundleTwistIso` agrees with the projective-bundle map induced
by `D ≅ D ⊗ M`. -/
theorem schemeProjectiveBundleTwistIso_eq_map_of_trivial
    {T : Scheme.{u}} (D : T.Modules) [D.IsQuasicoherent] (M : InvertibleSheaf T)
    (trivM : 𝟙_ T.Modules ≅ M.obj) :
    letI : SheafOfModules.isInvertible T M.obj := M.property
    letI : (D ⊗ M.obj).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj T D M.obj
    let τ : D ≅ D ⊗ M.obj := (ρ_ D).symm ≪≫ MonoidalCategory.whiskerLeftIso D trivM
    let τpb : (Scheme.Modules.pullback (𝟙 T)).obj D ≅ D ⊗ M.obj :=
      (Scheme.Modules.pullbackId T).app D ≪≫ τ
    (schemeProjectiveBundleTwistIso T D M).hom =
      @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D (D ⊗ M.obj) _ _
        τpb.hom (@IsIso.epi_of_iso _ _ _ _ τpb.hom τpb.isIso_hom) := by
  have : SheafOfModules.isInvertible T M.obj := M.property
  have : (D ⊗ M.obj).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj T D M.obj
  intro τ τpb
  let D_DM := projectiveBundleGluingData (D ⊗ M.obj)
  let 𝒰 : Scheme.OpenCover.{u} (D ⊗ M.obj).projectiveBundle := D_DM.cover
  apply 𝒰.hom_ext
  intro U'
  let U : T.affineOpens := U'
  let one : Γ(𝟙_ T.Modules, U.1) := (1 : Γ(T, U.1))
  let t : Γ(M.obj, U.1) := trivM.hom.app U.1 one
  have ht : U.1 ≤ M.obj.nonvanishingLocus t := by
    have h₁ : M.obj.nonvanishingLocus t = (𝟙_ T.Modules).nonvanishingLocus one :=
      Scheme.Modules.nonvanishingLocus_hom_app trivM one
    rw [h₁]
    change U.1 ≤ Scheme.Modules.nonvanishingLocus (SheafOfModules.unit T.ringCatSheaf)
      (show Γ(SheafOfModules.unit T.ringCatSheaf, U.1) from (1 : Γ(T, U.1)))
    rw [Scheme.Modules.nonvanishingLocus_unit (1 : Γ(T, U.1))]
    simp
  have hspan_t : Submodule.span Γ(T, U.1) (Set.range (Scheme.Modules.tmulRight D t)) = ⊤ := by
    have hbij : Function.Bijective (Scheme.Modules.tmulRight D t) :=
      Scheme.Modules.bijective_tmulRight D t fun W j ↦ by
        have h := (Scheme.Modules.le_nonvanishingLocus_iff t (𝟙 U.1)).mp ht W j
        simpa using h
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := hbij.surjective y
    exact Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨m, hm, hs, hchart⟩ :=
    Scheme.Modules.projectiveBundleMap_chart (𝟙 T) D (D ⊗ M.obj) τpb.hom U U (by simp)
  have hmeq : ∀ s : Γ(D, U.1), m s = Scheme.Modules.tmulRight D t s := by
    intro s
    rw [hm]
    have hId : (((Scheme.Modules.pullbackId T).hom.app D).app U.1)
        (Scheme.Hom.pullbackSectionsLE (𝟙 T) D U.1 U.1 (by simp) s) = s := by
      rw [Scheme.Hom.pullbackSectionsLE_apply]
      have hnat := Scheme.Modules.Hom.naturality_apply ((Scheme.Modules.pullbackId T).hom.app D)
        (homOfLE (by simp : U.1 ≤ (𝟙 T) ⁻¹ᵁ U.1)) (Scheme.Hom.pullbackSections (𝟙 T) D U.1 s)
      have hId0 : (((Scheme.Modules.pullbackId T).hom.app D).app ((𝟙 T) ⁻¹ᵁ U.1))
          (Scheme.Hom.pullbackSections (𝟙 T) D U.1 s) = s :=
        Scheme.Hom.pullbackSections_id D U.1 s
      rw [hnat, hId0]
      change (D.presheaf.map (𝟙 U.1).op) s = s
      simp
    change (D ◁ trivM.hom).app U.1 ((ρ_ D).inv.app U.1
      ((((Scheme.Modules.pullbackId T).hom.app D).app U.1)
        (Scheme.Hom.pullbackSectionsLE (𝟙 T) D U.1 U.1 (by simp) s))) =
      Scheme.Modules.tmulRight D t s
    rw [hId, Scheme.Modules.rightUnitor_inv_app_eq_tmulRight D s]
    rw [Scheme.Modules.tmulRight_apply D one s]
    rw [Scheme.Modules.tmulRight_apply D t s]
    rw [← MonoidalCategory.id_tensorHom]
    exact (congrArg (fun f => f (s ⊗ₜ one))
      (congrArg ModuleCat.Hom.hom
        (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor U.1) (𝟙 D) trivM.hom))).symm
  change colimit.ι D_DM.functor U ≫ (schemeProjectiveBundleTwistIso T D M).hom =
    colimit.ι D_DM.functor U ≫ Scheme.Modules.projectiveBundleMap (𝟙 T) D (D ⊗ M.obj) τpb.hom
  rw [schemeProjectiveBundleTwistIso_chart T D M U t ht hspan_t, hchart]
  congr 1
  have hφ : CommRingCat.ofHom
      ((T.presheaf.map (homOfLE (by simp : U.1 ≤ (𝟙 T) ⁻¹ᵁ U.1)).op).hom.comp
        (Scheme.Hom.app (𝟙 T) U.1).hom) = 𝟙 Γ(T, U.1) ≫ 𝟙 Γ(T, U.1) := by
    ext r
    simp only [CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      Scheme.Hom.id_app, Category.comp_id]
    change (T.presheaf.map (𝟙 U.1).op) r = r
    simp
  have hspan_id : Submodule.span Γ(T, U.1)
      (Set.range (LinearMap.id : Γ(D ⊗ M.obj, U.1) →ₗ[Γ(T, U.1)] Γ(D ⊗ M.obj, U.1))) = ⊤ := by
    rw [LinearMap.id_coe, Set.range_id, Submodule.span_univ]
  have hmap := affineProjectiveBundle.mapHom_eq_comp hφ
    (Scheme.Modules.tmulRight D t)
    (LinearMap.id : Γ(D ⊗ M.obj, U.1) →ₗ[Γ(T, U.1)] Γ(D ⊗ M.obj, U.1))
    m
    hmeq
    hspan_t hspan_id hs
  have hid_eq : affineProjectiveBundle.mapHom (𝟙 Γ(T, U.1))
      (LinearMap.id : Γ(D ⊗ M.obj, U.1) →ₗ[Γ(T, U.1)] Γ(D ⊗ M.obj, U.1)) hspan_id = 𝟙 _ :=
    affineProjectiveBundle.mapHom_eq_id rfl _ (fun _ => rfl) hspan_id
  rw [hid_eq, Category.id_comp] at hmap
  exact hmap.symm

end HodgeAtoms.Stack
