module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.global_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.overlap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_cartesian_map_of_iso
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.RingTheory.Etale.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.CategoryTheory.EquivalenceRelation
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_cartesian_map_of_iso


@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The affine extension-of-scalars squares glue to the projective-bundle base change
at the universe of the schemes. -/
@[blueprint "projective_bundle_cartesian_map_of_iso"]
theorem projectiveBundleMapOfIso_existsUnique {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : T.Modules) (D' : T'.Modules) [D.IsQuasicoherent] [D'.IsQuasicoherent]
    (e : (Scheme.Modules.pullback g).obj D ≅ D') :
    ∃! k : D'.projectiveBundle ⟶ D.projectiveBundle,
      IsPullback k D'.projectiveBundleπ D.projectiveBundleπ g ∧
        ProjectiveBundleMapAgreesOnAffines g D D' e k := by
  classical
  let sections (U : T.affineOpens) (V : T'.affineOpens)
      (h : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)) :
      Γ(D, (U : T.Opens)) →ₛₗ[
        (T'.presheaf.map (homOfLE h).op).hom.comp (g.app (U : T.Opens)).hom]
        Γ(D', (V : T'.Opens)) :=
    { toFun := fun m => e.hom.app (V : T'.Opens) (g.pullbackSectionsLE D U V h m)
      map_add' := fun m n => by rw [map_add, map_add]
      map_smul' := fun r m => by
        rw [map_smulₛₗ, e.hom.app_smul]
        rfl }
  have hSections (U : T.affineOpens) (V : T'.affineOpens)
      (h : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)) :
      Submodule.span Γ(T', (V : T'.Opens)) (Set.range (sections U V h)) = ⊤ ∧
      ∀ (M : Type u) [AddCommGroup M] [Module Γ(T', (V : T'.Opens)) M]
        (q : Γ(D, (U : T.Opens)) →ₛₗ[(g.appLE U V h).hom] M),
        ∃ q' : Γ(D', (V : T'.Opens)) →ₗ[Γ(T', (V : T'.Opens))] M,
          ∀ m, q' (sections U V h m) = q m := by
    let R := Γ(T, (U : T.Opens))
    let S := Γ(T', (V : T'.Opens))
    let ψ : R →+* S := (g.appLE U V h).hom
    let _ : Algebra R S := ψ.toAlgebra
    let _ : Module R Γ(D', (V : T'.Opens)) := Module.compHom _ ψ
    let _ : IsScalarTower R S Γ(D', (V : T'.Opens)) := IsScalarTower.of_compHom _ _ _
    let σ : Γ(D, (U : T.Opens)) →ₗ[R] Γ(D', (V : T'.Opens)) :=
      { toFun := sections U V h
        map_add' := map_add _
        map_smul' := (sections U V h).map_smulₛₗ }
    have hBC : IsBaseChange S σ :=
      g.isBaseChange_app_pullbackSectionsLE_of_isIso D e.hom U.2 V.2 h
        (fun _ => rfl) σ (fun _ => rfl)
    constructor
    · refine eq_top_iff.mpr fun n _ => hBC.inductionOn n (fun m => ?_)
        (fun s n hn => Submodule.smul_mem _ s hn) (fun _ _ hn hn' => add_mem hn hn')
      exact Submodule.subset_span ⟨m, rfl⟩
    · intro M _ _ q
      let _ : Module R M := Module.compHom M ψ
      let _ : IsScalarTower R S M := IsScalarTower.of_compHom _ _ _
      let qR : Γ(D, (U : T.Opens)) →ₗ[R] M :=
        { toFun := q, map_add' := map_add _, map_smul' := q.map_smulₛₗ }
      exact ⟨hBC.lift qR, hBC.lift_eq qR⟩
  have hSectionSpec (U : T.affineOpens) (V : T'.affineOpens)
      (h : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)) (s : Γ(D, (U : T.Opens))) :
      sections U V h s =
        e.hom.app (V : T'.Opens) (((Scheme.Modules.pullback g).obj D).val.map
          (homOfLE h).op (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).app
            (U : T.Opens) s)) := by
    change e.hom.app (V : T'.Opens) (g.pullbackSectionsLE D U V h s) = _
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    rfl
  have hOverlap :
      ∀ (U₁ U₂ : T.Opens) (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
        (V₁ V₂ : T'.Opens) (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
        (hV₁U₁ : V₁ ≤ g ⁻¹ᵁ U₁) (hV₂U₂ : V₂ ≤ g ⁻¹ᵁ U₂),
        ∃ hs₁ : Submodule.span (Γ(T', V₁))
            (Set.range (sections ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁)) = ⊤,
        ∃ hs₂ : Submodule.span (Γ(T', V₂))
            (Set.range (sections ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂)) = ⊤,
          pullback.fst
              (colimit.ι (projectiveBundleGluingData D').functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData D').functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((T'.presheaf.map (homOfLE hV₁U₁).op).hom.comp (g.app U₁).hom))
                (sections ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁) hs₁ ≫
              colimit.ι (projectiveBundleGluingData D).functor ⟨U₁, hU₁⟩) =
          pullback.snd
              (colimit.ι (projectiveBundleGluingData D').functor ⟨V₁, hV₁⟩)
              (colimit.ι (projectiveBundleGluingData D').functor ⟨V₂, hV₂⟩) ≫
            (affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((T'.presheaf.map (homOfLE hV₂U₂).op).hom.comp (g.app U₂).hom))
                (sections ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂) hs₂ ≫
              colimit.ι (projectiveBundleGluingData D).functor ⟨U₂, hU₂⟩) := by
    intro U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    obtain ⟨m₁, hm₁, hs₁, m₂, hm₂, hs₂, heq⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.projectiveBundle_map_agrees_on_overlaps
        g D D' e.hom U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ hV₁U₁ hV₂U₂
    have hEq₁ : m₁ = sections ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ := by
      ext s
      calc
        m₁ s = e.hom.app V₁ (((Scheme.Modules.pullback g).obj D).val.map
            (homOfLE hV₁U₁).op (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).app
              U₁ s)) := hm₁ s
        _ = sections ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s :=
          (hSectionSpec ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁ s).symm
    have hEq₂ : m₂ = sections ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ := by
      ext s
      calc
        m₂ s = e.hom.app V₂ (((Scheme.Modules.pullback g).obj D).val.map
            (homOfLE hV₂U₂).op (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).app
              U₂ s)) := hm₂ s
        _ = sections ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s :=
          (hSectionSpec ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂ s).symm
    exact ⟨(hSections ⟨U₁, hU₁⟩ ⟨V₁, hV₁⟩ hV₁U₁).1,
      (hSections ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ hV₂U₂).1,
      by simpa only [hEq₁, hEq₂] using heq⟩
  have hChart (U : T.affineOpens) (V : T'.affineOpens)
      (h : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)) :
      IsPullback
        (affineProjectiveBundle.mapHom
          (CommRingCat.ofHom
            ((T'.presheaf.map (homOfLE h).op).hom.comp (g.app (U : T.Opens)).hom))
          (sections U V h) (hSections U V h).1)
        ((projectiveBundleNatTrans D').app V) ((projectiveBundleNatTrans D).app U)
        (g.resLE U V h) := by
    let ψ := CommRingCat.ofHom
      ((T'.presheaf.map (homOfLE h).op).hom.comp (g.app (U : T.Opens)).hom)
    have hψ : ψ = g.appLE U V h := rfl
    let iU := (affineOpens_isAffineOpen U).isoSpec
    let iV := (affineOpens_isAffineOpen V).isoSpec
    have hw : Spec.map ψ ≫ iU.inv = iV.inv ≫ g.resLE U V h := by
      rw [hψ]
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact Scheme.Opens.toSpecΓ_SpecMap_appLE g U V h
    have hSpec : IsPullback (Spec.map ψ) iV.inv iU.inv
        (g.resLE U V h) := IsPullback.of_vert_isIso ⟨hw⟩
    exact (affineProjectiveBundle.isPullback_mapHom ψ (sections U V h)
      (hSections U V h).1
      (fun M _ _ q => (hSections U V h).2 M q)).flip.paste_vert hSpec
  have hGlobal := Scheme.Modules.existsUnique_projectiveBundleMap_canonical
    g D D' e.hom sections hSectionSpec hOverlap
  obtain ⟨k, hk, hk_unique⟩ := hGlobal
  have hcart : IsPullback k D'.projectiveBundleπ D.projectiveBundleπ g := by
    let DX := projectiveBundleGluingData D
    let DY := projectiveBundleGluingData D'
    let I :=
      { p : T.affineOpens × T'.affineOpens //
          (p.2 : T'.Opens) ≤ g ⁻¹ᵁ (p.1 : T.Opens) }
    let U (i : I) : T.affineOpens := i.val.1
    let V (i : I) : T'.affineOpens := i.val.2
    let h (i : I) : (V i : T'.Opens) ≤ g ⁻¹ᵁ (U i : T.Opens) := i.property
    have hCover (y : T') : ∃ i : I, y ∈ (V i : T'.Opens) := by
      obtain ⟨U, hU, hyU, -⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
          (TopologicalSpace.Opens.mem_top (g y))
      obtain ⟨V, hV, hyV, hVU⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp T'.isBasis_affineOpens
          (show y ∈ g ⁻¹ᵁ U from hyU)
      exact ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, hyV⟩
    let B : T'.OpenCover :=
      { I₀ := I
        X := fun i => (V i : T'.Opens).toScheme
        f := fun i => (V i : T'.Opens).ι
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          refine ⟨fun y => ?_, fun i => inferInstanceAs (IsOpenImmersion (V i : T'.Opens).ι)⟩
          obtain ⟨i, hi⟩ := hCover y
          exact ⟨i, ⟨⟨y, hi⟩, rfl⟩⟩ }
    refine (Scheme.isPullback_of_openCover D'.projectiveBundleπ k g
      D.projectiveBundleπ B ?_).flip
    intro i
    change I at i
    let ψ := CommRingCat.ofHom
      ((T'.presheaf.map (homOfLE (h i)).op).hom.comp (g.app (U i : T.Opens)).hom)
    obtain ⟨hspan, heq⟩ := hk.2 (U i) (V i) (h i)
    let aLocal : (projectiveBundleFunctor D').obj (V i) ⟶ D.projectiveBundle :=
      affineProjectiveBundle.mapHom ψ (sections (U i) (V i) (h i)) hspan ≫
        colimit.ι DX.functor (U i)
    have ha : colimit.ι DY.functor (V i) ≫ k = aLocal := by
      dsimp only [aLocal]
      exact heq
    have hLocal : IsPullback aLocal (DY.natTrans.app (V i)) D.projectiveBundleπ
        ((V i : T'.Opens).ι ≫ g) := by
      have hspanEq : hspan = (hSections (U i) (V i) (h i)).1 := Subsingleton.elim _ _
      have hChart' : IsPullback
          (affineProjectiveBundle.mapHom ψ (sections (U i) (V i) (h i)) hspan)
          ((projectiveBundleNatTrans D').app (V i))
          ((projectiveBundleNatTrans D).app (U i)) (g.resLE (U i) (V i) (h i)) := by
        rw [hspanEq]
        exact hChart (U i) (V i) (h i)
      have hp : IsPullback aLocal (DY.natTrans.app (V i)) D.projectiveBundleπ
          (g.resLE (U i) (V i) (h i) ≫ (U i : T.Opens).ι) := by
        dsimp only [aLocal, DX, DY]
        exact hChart'.paste_horiz (DX.isPullback_natTrans_ι_toBase (U i)).flip
      exact (g.resLE_comp_ι (h i)) ▸ hp
    let hV := (DY.isPullback_natTrans_ι_toBase (V i)).flip
    let eV := hV.isoPullback
    refine hLocal.flip.of_iso eV (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans hV.isoPullback_hom_snd.symm
    · exact (Category.comp_id _).trans (ha.symm.trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ k) hV.isoPullback_hom_fst)).symm))
  have hagree : ProjectiveBundleMapAgreesOnAffines g D D' e k := by
    intro U V hVU
    obtain ⟨hspan, heq⟩ := hk.2 U V hVU
    refine ⟨sections U V hVU, ?_, ⟨hspan, heq⟩⟩
    intro s
    exact hSectionSpec U V hVU s
  refine ⟨k, ⟨hcart, hagree⟩, ?_⟩
  intro k' hk'
  have hEq : k' = k := by
    apply hk_unique k'
    constructor
    · exact hk'.1.w
    · intro U V hVU
      obtain ⟨sectionMap, hsection, hdata⟩ := hk'.2 U V hVU
      obtain ⟨hspan, heq⟩ := hdata
      have hMap : sectionMap = sections U V hVU := by
        ext s
        calc
          sectionMap s = e.hom.app (V : T'.Opens)
              (((Scheme.Modules.pullback g).obj D).val.map (homOfLE hVU).op
                (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).app
                  (U : T.Opens) s)) := hsection s
          _ = sections U V hVU s := (hSectionSpec U V hVU s).symm
      have hspan' : Submodule.span (Γ(T', (V : T'.Opens)))
          (Set.range (sections U V hVU)) = ⊤ := by
        simpa only [hMap] using hspan
      exact ⟨hspan', by simpa only [hMap] using heq⟩
  exact hEq

end HodgeAtoms.Stack
