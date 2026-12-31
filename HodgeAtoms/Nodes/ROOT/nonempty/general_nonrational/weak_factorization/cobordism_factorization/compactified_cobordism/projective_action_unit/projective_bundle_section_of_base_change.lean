module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_of_pullback_id

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The unit section of a base-change comparison, for the canonical affine-chart
comparison of the identity on `f* E`, is the projective-bundle map of the
isomorphism `u* (f* E) ≅ E` coming from `u ≫ f = 𝟙`. -/
@[blueprint "projective_bundle_section_of_base_change"]
theorem projectiveBundle_section_of_baseChange
    {X Y : Scheme} (f : Y ⟶ X) (u : X ⟶ Y) (hu : u ≫ f = 𝟙 X)
    (E : X.Modules) [hE : E.IsQuasicoherent]
    (hq : ((Scheme.Modules.pullback f).obj E).IsQuasicoherent)
    (e : @Scheme.Modules.projectiveBundle Y ((Scheme.Modules.pullback f).obj E) hq ≅
      pullback E.projectiveBundleπ f)
    (heSnd : e.hom ≫ pullback.snd E.projectiveBundleπ f =
      @Scheme.Modules.projectiveBundleπ Y ((Scheme.Modules.pullback f).obj E) hq)
    (heChart : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      ∃ sectionMap : Γ(E, (U : X.Opens)) →ₛₗ[
          (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
          Γ((Scheme.Modules.pullback f).obj E, (V : Y.Opens)),
        (∀ s, sectionMap s =
          ((Scheme.Modules.pullback f).obj E).presheaf.map (homOfLE hVU).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
              (U : X.Opens) s)) ∧
        ∃ hspan : Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range sectionMap) = ⊤,
          colimit.ι (projectiveBundleGluingData ((Scheme.Modules.pullback f).obj E)).functor V ≫
              e.hom ≫ pullback.fst E.projectiveBundleπ f =
            affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
              sectionMap hspan ≫
            colimit.ι (projectiveBundleGluingData E).functor U) :
    let ψ : (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback f).obj E) ⟶ E :=
      (Scheme.Modules.pullbackComp u f).hom.app E ≫
        (Scheme.Modules.pullbackCongr hu).hom.app E ≫
        (Scheme.Modules.pullbackId X).hom.app E
    ∀ (_ : Epi ψ),
      pullback.lift (𝟙 E.projectiveBundle) (E.projectiveBundleπ ≫ u)
          (by rw [Category.id_comp, Category.assoc, hu, Category.comp_id]) ≫ e.inv =
        letI : ((Scheme.Modules.pullback f).obj E).IsQuasicoherent := hq
        Scheme.Modules.projectiveBundleMap u ((Scheme.Modules.pullback f).obj E) E ψ := by
  intro ψ hψEpi
  letI : ((Scheme.Modules.pullback f).obj E).IsQuasicoherent := hq
  haveI : Epi ψ := hψEpi
  have hf : e.hom ≫ pullback.fst E.projectiveBundleπ f =
      Scheme.Modules.projectiveBundleMap f E ((Scheme.Modules.pullback f).obj E)
        (𝟙 ((Scheme.Modules.pullback f).obj E)) := by
    let 𝒰 : Scheme.OpenCover ((Scheme.Modules.pullback f).obj E).projectiveBundle :=
      { I₀ := {p : X.affineOpens × Y.affineOpens // (p.2 : Y.Opens) ≤ f ⁻¹ᵁ (p.1 : X.Opens)}
        X := fun p => (projectiveBundleFunctor ((Scheme.Modules.pullback f).obj E)).obj p.1.2
        f := fun p => colimit.ι
          (projectiveBundleGluingData ((Scheme.Modules.pullback f).obj E)).functor p.1.2
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          refine ⟨fun x => ?_, fun i =>
            (projectiveBundleGluingData ((Scheme.Modules.pullback f).obj E)).cover.map_prop
              i.1.2⟩
          obtain ⟨U, hUaff, hfxU, -⟩ :=
            TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
              (TopologicalSpace.Opens.mem_top
                (f (((Scheme.Modules.pullback f).obj E).projectiveBundleπ x)))
          obtain ⟨V, hVaff, hxV, hVU⟩ :=
            TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
              (show ((Scheme.Modules.pullback f).obj E).projectiveBundleπ x ∈
                f ⁻¹ᵁ (U : X.Opens) from hfxU)
          refine ⟨⟨(⟨U, hUaff⟩, ⟨V, hVaff⟩), hVU⟩, ?_⟩
          have hxrange : x ∈
              (projectiveBundleGluingData ((Scheme.Modules.pullback f).obj E)).toBase ⁻¹'
                Set.range (Y.directedAffineCover.f ⟨V, hVaff⟩) :=
            ⟨⟨((Scheme.Modules.pullback f).obj E).projectiveBundleπ x, hxV⟩, rfl⟩
          rwa [(projectiveBundleGluingData ((Scheme.Modules.pullback f).obj E)).preimage_toBase_eq_range_ι
            ⟨V, hVaff⟩] at hxrange }
    apply 𝒰.hom_ext
    rintro ⟨⟨U, V⟩, hVU⟩
    show colimit.ι (projectiveBundleGluingData ((Scheme.Modules.pullback f).obj E)).functor V ≫
        (e.hom ≫ pullback.fst E.projectiveBundleπ f) =
      colimit.ι (projectiveBundleGluingData ((Scheme.Modules.pullback f).obj E)).functor V ≫
        Scheme.Modules.projectiveBundleMap f E ((Scheme.Modules.pullback f).obj E)
          (𝟙 ((Scheme.Modules.pullback f).obj E))
    obtain ⟨sectionMap, hsec_spec, hspan_e, hechart⟩ := heChart U V hVU
    obtain ⟨m, hm_spec, hm_span, hm_chart⟩ :=
      Scheme.Modules.projectiveBundleMap_chart f E ((Scheme.Modules.pullback f).obj E)
        (𝟙 ((Scheme.Modules.pullback f).obj E)) U V hVU
    have hmap_eq : m = sectionMap := by
      ext s
      rw [hm_spec s, hsec_spec s]
      simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
      rfl
    subst hmap_eq
    rw [hechart, hm_chart]
  have hfst : Scheme.Modules.projectiveBundleMap u ((Scheme.Modules.pullback f).obj E) E ψ ≫
        Scheme.Modules.projectiveBundleMap f E ((Scheme.Modules.pullback f).obj E)
          (𝟙 ((Scheme.Modules.pullback f).obj E)) =
      𝟙 E.projectiveBundle := by
    have hmapψ : (Scheme.Modules.pullback u).map (𝟙 ((Scheme.Modules.pullback f).obj E)) ≫
        ψ = ψ := by
      rw [(Scheme.Modules.pullback u).map_id]
      exact Category.id_comp ψ
    have hstep : (Scheme.Modules.pullbackComp u f).inv.app E ≫
        (Scheme.Modules.pullback u).map (𝟙 ((Scheme.Modules.pullback f).obj E)) ≫ ψ =
        (Scheme.Modules.pullbackComp u f).inv.app E ≫ ψ :=
      congrArg (fun t => (Scheme.Modules.pullbackComp u f).inv.app E ≫ t) hmapψ
    haveI : Epi ((Scheme.Modules.pullbackComp u f).inv.app E ≫
        (Scheme.Modules.pullback u).map (𝟙 ((Scheme.Modules.pullback f).obj E)) ≫ ψ) := by
      rw [hstep]
      infer_instance
    have hinner : (Scheme.Modules.pullbackComp u f).inv.app E ≫
        (Scheme.Modules.pullback u).map (𝟙 ((Scheme.Modules.pullback f).obj E)) ≫ ψ =
        (Scheme.Modules.pullbackCongr hu).hom.app E ≫
          (Scheme.Modules.pullbackId X).hom.app E := by
      rw [hstep]
      exact Iso.inv_hom_id_app_assoc (Scheme.Modules.pullbackComp u f) E
        ((Scheme.Modules.pullbackCongr hu).hom.app E ≫
          (Scheme.Modules.pullbackId X).hom.app E)
    have hcomp := HodgeAtoms.projectiveBundleMap_comp_pullback_universe u f E
      ((Scheme.Modules.pullback f).obj E) E (𝟙 ((Scheme.Modules.pullback f).obj E)) ψ
    have hcongr := HodgeAtoms.projectiveBundleMap_congr_pullback_universe (E := E) (F := E) hu
      ((Scheme.Modules.pullbackId X).hom.app E)
      ((Scheme.Modules.pullbackComp u f).inv.app E ≫
        (Scheme.Modules.pullback u).map (𝟙 ((Scheme.Modules.pullback f).obj E)) ≫ ψ)
      hinner.symm
    exact hcomp.trans (hcongr.symm.trans (HodgeAtoms.projectiveBundleMap_of_pullbackId E).2)
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, hf]
    exact hfst.symm
  · rw [pullback.lift_snd, Category.assoc, heSnd]
    exact Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ u
      ((Scheme.Modules.pullback f).obj E) E ψ |>.symm

end HodgeAtoms
