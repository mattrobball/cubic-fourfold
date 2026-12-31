module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.induced_projective_bundle_action_spec
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_associativity.projective_action_mul_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_associativity.projective_action_reassoc_lift

/-!
Associativity for the projective-bundle action induced by a coherent linearization
for a group scheme `G` over a base scheme `S`. Using the cocycle condition
supplied by the linearization, the action on the native
`Over S` carrier `Over.mk (E.projectiveBundleπ ≫ p)` induced by
`HodgeAtoms.inducedProjectiveBundleActionGeneral` along the group multiplication map
`μ[G] ▷ P_over` agrees with the composite obtained by applying
`HodgeAtoms.inducedProjectiveBundleActionGeneral` twice after the native monoidal
associator `(α_ G G P_over).hom` on `(G ⊗ G) ⊗ Over.mk (E.projectiveBundleπ ≫ p)`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The first component of the canonical base-change comparison, along the
pullback projection to the projective bundle, is the projective-bundle map
induced by the identity of the pulled-back module. The chart hypothesis is
the canonical affine-chart formula: detection on affine charts identifies
the chart map of the comparison with the chart map of
`Scheme.Modules.projectiveBundleMap` of the identity. -/
lemma canonicalProjectiveBaseChange_hom_fst
    {X Y : Scheme} (f : Y ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
    (hq : ((Scheme.Modules.pullback f).obj E).IsQuasicoherent)
    (e : @Scheme.Modules.projectiveBundle Y ((Scheme.Modules.pullback f).obj E) hq ≅
      Limits.pullback E.projectiveBundleπ f)
    (heChart : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      ∃ sectionMap : Γ(E, (U : X.Opens)) →ₛₗ[
          (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
          Γ((Scheme.Modules.pullback f).obj E, (V : Y.Opens)),
        (∀ s, sectionMap s =
          ((Iso.refl ((Scheme.Modules.pullback f).obj E)).inv.app (V : Y.Opens))
            (((Scheme.Modules.pullback f).obj E).presheaf.map (homOfLE hVU).op
              (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app
                (U : X.Opens) s))) ∧
        ∃ hspan : Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range sectionMap) = ⊤,
          Limits.colimit.ι (projectiveBundleGluingData
              ((Scheme.Modules.pullback f).obj E)).functor V ≫
              e.hom ≫ Limits.pullback.fst E.projectiveBundleπ f =
            affineProjectiveBundle.mapHom
              (CommRingCat.ofHom
                ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom))
              sectionMap hspan ≫
            Limits.colimit.ι (projectiveBundleGluingData E).functor U) :
    e.hom ≫ Limits.pullback.fst E.projectiveBundleπ f =
      Scheme.Modules.projectiveBundleMap f E ((Scheme.Modules.pullback f).obj E)
        (𝟙 ((Scheme.Modules.pullback f).obj E)) := by
  letI : ((Scheme.Modules.pullback f).obj E).IsQuasicoherent := hq
  let 𝒰 : Scheme.OpenCover ((Scheme.Modules.pullback f).obj E).projectiveBundle :=
    { I₀ := {p : X.affineOpens × Y.affineOpens // (p.2 : Y.Opens) ≤ f ⁻¹ᵁ (p.1 : X.Opens)}
      X := fun p => (projectiveBundleFunctor ((Scheme.Modules.pullback f).obj E)).obj p.1.2
      f := fun p => Limits.colimit.ι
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
  show Limits.colimit.ι (projectiveBundleGluingData ((Scheme.Modules.pullback f).obj E)).functor V ≫
      (e.hom ≫ Limits.pullback.fst E.projectiveBundleπ f) =
    Limits.colimit.ι (projectiveBundleGluingData ((Scheme.Modules.pullback f).obj E)).functor V ≫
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

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical projective-bundle base-change comparisons
under a base map: pulling the comparison for `q` back along `u : Z ⟶ Y`
(the case `u = μ[G] ▷ X` for the multiplication side of the projective
action associativity law) and then applying the projective-bundle map of
`φ` agrees with the inverse comparison for `v ≫ q`, where `u ≫ q = v ≫ q`,
followed by the projective-bundle map of the reassociated pulled-back
module map `ψ`. The two comparisons are used only through their first
components (`heFst`, `heFFst`, supplied by
`canonicalProjectiveBaseChange_hom_fst`) and their second components
(`heSnd`, `heFSnd`); the composite is identified by the pullback
`fst`/`snd` equations, `projectiveBundleMap_comp_pullback`, and
`projectiveBundleMap_congr_pullback`. -/
private lemma canonicalProjectiveBaseChange_naturality_mul
    {X Y Z : Scheme} (q : Y ⟶ X) (u v : Z ⟶ Y) (huq : u ≫ q = v ≫ q)
    (a : Y ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
    (hqE : ((Scheme.Modules.pullback q).obj E).IsQuasicoherent)
    (hF : ((Scheme.Modules.pullback (v ≫ q)).obj E).IsQuasicoherent)
    (φ : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E) [Epi φ]
    (ψ : (Scheme.Modules.pullback (u ≫ a)).obj E ⟶
      (Scheme.Modules.pullback (v ≫ q)).obj E) [Epi ψ]
    (hψ : ψ = (Scheme.Modules.pullbackComp u a).inv.app E ≫
      (Scheme.Modules.pullback u).map φ ≫
        ((Scheme.Modules.pullbackComp u q).hom.app E ≫
          (Scheme.Modules.pullbackCongr huq).hom.app E))
    (e : @Scheme.Modules.projectiveBundle Y ((Scheme.Modules.pullback q).obj E) hqE ≅
      Limits.pullback E.projectiveBundleπ q)
    (heSnd : e.hom ≫ Limits.pullback.snd E.projectiveBundleπ q =
      @Scheme.Modules.projectiveBundleπ Y ((Scheme.Modules.pullback q).obj E) hqE)
    (heFst : e.hom ≫ Limits.pullback.fst E.projectiveBundleπ q =
      Scheme.Modules.projectiveBundleMap q E ((Scheme.Modules.pullback q).obj E)
        (𝟙 ((Scheme.Modules.pullback q).obj E)))
    (eF : @Scheme.Modules.projectiveBundle Z
        ((Scheme.Modules.pullback (v ≫ q)).obj E) hF ≅
      Limits.pullback E.projectiveBundleπ (v ≫ q))
    (heFSnd : eF.hom ≫ Limits.pullback.snd E.projectiveBundleπ (v ≫ q) =
      @Scheme.Modules.projectiveBundleπ Z ((Scheme.Modules.pullback (v ≫ q)).obj E) hF)
    (heFFst : eF.hom ≫ Limits.pullback.fst E.projectiveBundleπ (v ≫ q) =
      Scheme.Modules.projectiveBundleMap (v ≫ q) E
        ((Scheme.Modules.pullback (v ≫ q)).obj E)
        (𝟙 ((Scheme.Modules.pullback (v ≫ q)).obj E))) :
    Limits.pullback.map E.projectiveBundleπ (v ≫ q) E.projectiveBundleπ q
        (𝟙 _) u (𝟙 _) (by simp) (by simpa using huq.symm) ≫ e.inv ≫
        Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ =
      eF.inv ≫ Scheme.Modules.projectiveBundleMap (u ≫ a) E
        ((Scheme.Modules.pullback (v ≫ q)).obj E) ψ := by
  subst hψ
  letI : ((Scheme.Modules.pullback q).obj E).IsQuasicoherent := hqE
  letI : ((Scheme.Modules.pullback (v ≫ q)).obj E).IsQuasicoherent := hF
  set θ : (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback q).obj E) ⟶
      (Scheme.Modules.pullback (v ≫ q)).obj E :=
    (Scheme.Modules.pullbackComp u q).hom.app E ≫
      (Scheme.Modules.pullbackCongr huq).hom.app E with hθdef
  haveI : Epi θ := by
    rw [hθdef]
    infer_instance
  haveI : Epi ((Scheme.Modules.pullback u).map φ) := inferInstance
  have hnat : eF.hom ≫ Limits.pullback.map E.projectiveBundleπ (v ≫ q)
        E.projectiveBundleπ q (𝟙 _) u (𝟙 _) (by simp) (by simpa using huq.symm) =
      Scheme.Modules.projectiveBundleMap u ((Scheme.Modules.pullback q).obj E)
          ((Scheme.Modules.pullback (v ≫ q)).obj E) θ ≫ e.hom := by
    apply Limits.pullback.hom_ext
    · calc (eF.hom ≫ Limits.pullback.map E.projectiveBundleπ (v ≫ q)
            E.projectiveBundleπ q (𝟙 _) u (𝟙 _) (by simp) (by simpa using huq.symm)) ≫
            Limits.pullback.fst E.projectiveBundleπ q
          = eF.hom ≫ Limits.pullback.fst E.projectiveBundleπ (v ≫ q) := by
            rw [Category.assoc]
            congr 1
            rw [Limits.pullback.map, Limits.pullback.lift_fst, Category.comp_id]
        _ = Scheme.Modules.projectiveBundleMap (v ≫ q) E
              ((Scheme.Modules.pullback (v ≫ q)).obj E)
              (𝟙 ((Scheme.Modules.pullback (v ≫ q)).obj E)) := heFFst
        _ = Scheme.Modules.projectiveBundleMap (u ≫ q) E
              ((Scheme.Modules.pullback (v ≫ q)).obj E)
              ((Scheme.Modules.pullbackCongr huq).hom.app E) :=
            projectiveBundleMap_congr_pullback huq
              (𝟙 ((Scheme.Modules.pullback (v ≫ q)).obj E))
              ((Scheme.Modules.pullbackCongr huq).hom.app E) (Category.comp_id _)
        _ = Scheme.Modules.projectiveBundleMap (u ≫ q) E
              ((Scheme.Modules.pullback (v ≫ q)).obj E)
              ((Scheme.Modules.pullbackComp u q).inv.app E ≫
                (Scheme.Modules.pullback u).map
                  (𝟙 ((Scheme.Modules.pullback q).obj E)) ≫ θ) := by
            have hinner : (Scheme.Modules.pullbackComp u q).inv.app E ≫
                (Scheme.Modules.pullback u).map
                  (𝟙 ((Scheme.Modules.pullback q).obj E)) ≫ θ =
                (Scheme.Modules.pullbackCongr huq).hom.app E := by
              have hmapθ : (Scheme.Modules.pullback u).map
                    (𝟙 ((Scheme.Modules.pullback q).obj E)) ≫ θ = θ := by
                rw [(Scheme.Modules.pullback u).map_id]
                exact Category.id_comp θ
              have hstep : (Scheme.Modules.pullbackComp u q).inv.app E ≫
                  (Scheme.Modules.pullback u).map
                    (𝟙 ((Scheme.Modules.pullback q).obj E)) ≫ θ =
                  (Scheme.Modules.pullbackComp u q).inv.app E ≫ θ :=
                congrArg (fun t => (Scheme.Modules.pullbackComp u q).inv.app E ≫ t) hmapθ
              rw [hstep, hθdef]
              exact Iso.inv_hom_id_app_assoc (Scheme.Modules.pullbackComp u q) E
                ((Scheme.Modules.pullbackCongr huq).hom.app E)
            congr 1
            exact hinner.symm
        _ = Scheme.Modules.projectiveBundleMap u ((Scheme.Modules.pullback q).obj E)
              ((Scheme.Modules.pullback (v ≫ q)).obj E) θ ≫
            Scheme.Modules.projectiveBundleMap q E ((Scheme.Modules.pullback q).obj E)
              (𝟙 ((Scheme.Modules.pullback q).obj E)) := by
            haveI : Epi ((Scheme.Modules.pullbackComp u q).inv.app E ≫
                (Scheme.Modules.pullback u).map
                  (𝟙 ((Scheme.Modules.pullback q).obj E)) ≫ θ) := by
              rw [(Scheme.Modules.pullback u).map_id]
              infer_instance
            exact (projectiveBundleMap_comp_pullback u q E
              ((Scheme.Modules.pullback q).obj E)
              ((Scheme.Modules.pullback (v ≫ q)).obj E)
              (𝟙 ((Scheme.Modules.pullback q).obj E)) θ).symm
        _ = (Scheme.Modules.projectiveBundleMap u ((Scheme.Modules.pullback q).obj E)
              ((Scheme.Modules.pullback (v ≫ q)).obj E) θ ≫ e.hom) ≫
            Limits.pullback.fst E.projectiveBundleπ q := by
            rw [Category.assoc, heFst]
    · calc (eF.hom ≫ Limits.pullback.map E.projectiveBundleπ (v ≫ q)
            E.projectiveBundleπ q (𝟙 _) u (𝟙 _) (by simp) (by simpa using huq.symm)) ≫
            Limits.pullback.snd E.projectiveBundleπ q
          = eF.hom ≫ (Limits.pullback.snd E.projectiveBundleπ (v ≫ q) ≫ u) := by
            rw [Category.assoc]
            congr 1
            rw [Limits.pullback.map, Limits.pullback.lift_snd]
        _ = (eF.hom ≫ Limits.pullback.snd E.projectiveBundleπ (v ≫ q)) ≫ u :=
            (Category.assoc _ _ _).symm
        _ = @Scheme.Modules.projectiveBundleπ Z
              ((Scheme.Modules.pullback (v ≫ q)).obj E) hF ≫ u := by rw [heFSnd]
        _ = Scheme.Modules.projectiveBundleMap u ((Scheme.Modules.pullback q).obj E)
              ((Scheme.Modules.pullback (v ≫ q)).obj E) θ ≫
            @Scheme.Modules.projectiveBundleπ Y
              ((Scheme.Modules.pullback q).obj E) hqE :=
            (Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ u
              ((Scheme.Modules.pullback q).obj E)
              ((Scheme.Modules.pullback (v ≫ q)).obj E) θ).symm
        _ = (Scheme.Modules.projectiveBundleMap u ((Scheme.Modules.pullback q).obj E)
              ((Scheme.Modules.pullback (v ≫ q)).obj E) θ ≫ e.hom) ≫
            Limits.pullback.snd E.projectiveBundleπ q := by
            rw [Category.assoc, heSnd]
  apply (cancel_epi eF.hom).mp
  calc eF.hom ≫ (Limits.pullback.map E.projectiveBundleπ (v ≫ q)
          E.projectiveBundleπ q (𝟙 _) u (𝟙 _) (by simp) (by simpa using huq.symm) ≫
          e.inv ≫ Scheme.Modules.projectiveBundleMap a E
            ((Scheme.Modules.pullback q).obj E) φ)
      = (eF.hom ≫ Limits.pullback.map E.projectiveBundleπ (v ≫ q)
          E.projectiveBundleπ q (𝟙 _) u (𝟙 _) (by simp) (by simpa using huq.symm)) ≫
          e.inv ≫ Scheme.Modules.projectiveBundleMap a E
            ((Scheme.Modules.pullback q).obj E) φ := by
        simp only [← Category.assoc]
    _ = Scheme.Modules.projectiveBundleMap u ((Scheme.Modules.pullback q).obj E)
          ((Scheme.Modules.pullback (v ≫ q)).obj E) θ ≫
        Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ := by
        rw [hnat, Category.assoc _ e.hom _, ← Category.assoc e.hom e.inv _,
          Iso.hom_inv_id, Category.id_comp]
    _ = Scheme.Modules.projectiveBundleMap (u ≫ a) E
          ((Scheme.Modules.pullback (v ≫ q)).obj E)
          ((Scheme.Modules.pullbackComp u a).inv.app E ≫
            (Scheme.Modules.pullback u).map φ ≫ θ) := by
        haveI : Epi ((Scheme.Modules.pullbackComp u a).inv.app E ≫
            (Scheme.Modules.pullback u).map φ ≫ θ) := inferInstance
        exact projectiveBundleMap_comp_pullback u a E
          ((Scheme.Modules.pullback q).obj E)
          ((Scheme.Modules.pullback (v ≫ q)).obj E) φ θ
    _ = eF.hom ≫ (eF.inv ≫ Scheme.Modules.projectiveBundleMap (u ≫ a) E
          ((Scheme.Modules.pullback (v ≫ q)).obj E)
          ((Scheme.Modules.pullbackComp u a).inv.app E ≫
            (Scheme.Modules.pullback u).map φ ≫ θ)) := by
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Two-step (right-hand) factorization for the canonical projective-bundle
base-change comparisons. With `q, a : Y ⟶ X`, `b, r : Z ⟶ Y` and
`b ≫ q = r ≫ a`, a map `L` from the `(r ≫ q)`-pullback of `P_X(E)` to the
`q`-pullback whose first component is the `r`-pullback of the action route
(`pullback.map` along `r`, then `e.inv`, then the projective-bundle map of
`φ`) and whose second component is the second projection followed by `b`,
satisfies: `L` followed by `e.inv` and the projective-bundle map of `φ`
equals `eF.inv` followed by the projective-bundle map along `b ≫ a` of the
two-step reassociated composite of `φ` (pulled back along `b`, transported
along `b ≫ q = r ≫ a`, then pulled back along `r`). The inner `r`-step is
`canonicalProjectiveBaseChange_naturality_mul` with `u = v = r`; the outer
`b`-step is identified through its first and second pullback components by
`projectiveBundleMap_comp_pullback`, `projectiveBundleMap_congr_pullback`
and the `fst`/`snd` formulas for `e`, `eF`, `eFa`. -/
private lemma projectiveTwoActionFactorization
    {X Y Z : Scheme} (q a : Y ⟶ X) (b r : Z ⟶ Y) (hbq : b ≫ q = r ≫ a)
    (E : X.Modules) [E.IsQuasicoherent]
    (hqE : ((Scheme.Modules.pullback q).obj E).IsQuasicoherent)
    (hF : ((Scheme.Modules.pullback (r ≫ q)).obj E).IsQuasicoherent)
    (hFa : ((Scheme.Modules.pullback (r ≫ a)).obj E).IsQuasicoherent)
    (φ : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E) [Epi φ]
    (e : @Scheme.Modules.projectiveBundle Y ((Scheme.Modules.pullback q).obj E) hqE ≅
      Limits.pullback E.projectiveBundleπ q)
    (heSnd : e.hom ≫ Limits.pullback.snd E.projectiveBundleπ q =
      @Scheme.Modules.projectiveBundleπ Y ((Scheme.Modules.pullback q).obj E) hqE)
    (heFst : e.hom ≫ Limits.pullback.fst E.projectiveBundleπ q =
      Scheme.Modules.projectiveBundleMap q E ((Scheme.Modules.pullback q).obj E)
        (𝟙 ((Scheme.Modules.pullback q).obj E)))
    (eF : @Scheme.Modules.projectiveBundle Z
        ((Scheme.Modules.pullback (r ≫ q)).obj E) hF ≅
      Limits.pullback E.projectiveBundleπ (r ≫ q))
    (heFSnd : eF.hom ≫ Limits.pullback.snd E.projectiveBundleπ (r ≫ q) =
      @Scheme.Modules.projectiveBundleπ Z ((Scheme.Modules.pullback (r ≫ q)).obj E) hF)
    (heFFst : eF.hom ≫ Limits.pullback.fst E.projectiveBundleπ (r ≫ q) =
      Scheme.Modules.projectiveBundleMap (r ≫ q) E
        ((Scheme.Modules.pullback (r ≫ q)).obj E)
        (𝟙 ((Scheme.Modules.pullback (r ≫ q)).obj E)))
    (eFa : @Scheme.Modules.projectiveBundle Z
        ((Scheme.Modules.pullback (r ≫ a)).obj E) hFa ≅
      Limits.pullback E.projectiveBundleπ (r ≫ a))
    (heFaSnd : eFa.hom ≫ Limits.pullback.snd E.projectiveBundleπ (r ≫ a) =
      @Scheme.Modules.projectiveBundleπ Z ((Scheme.Modules.pullback (r ≫ a)).obj E) hFa)
    (heFaFst : eFa.hom ≫ Limits.pullback.fst E.projectiveBundleπ (r ≫ a) =
      Scheme.Modules.projectiveBundleMap (r ≫ a) E
        ((Scheme.Modules.pullback (r ≫ a)).obj E)
        (𝟙 ((Scheme.Modules.pullback (r ≫ a)).obj E)))
    (L : Limits.pullback E.projectiveBundleπ (r ≫ q) ⟶
      Limits.pullback E.projectiveBundleπ q)
    (hLfst : L ≫ Limits.pullback.fst E.projectiveBundleπ q =
      Limits.pullback.map E.projectiveBundleπ (r ≫ q) E.projectiveBundleπ q
          (𝟙 _) r (𝟙 _) (by simp) (by simp) ≫ e.inv ≫
        Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ)
    (hLsnd : L ≫ Limits.pullback.snd E.projectiveBundleπ q =
      Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ b) :
    L ≫ e.inv ≫
        Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ =
      eF.inv ≫ Scheme.Modules.projectiveBundleMap (b ≫ a) E
        ((Scheme.Modules.pullback (r ≫ q)).obj E)
        (((Scheme.Modules.pullbackComp b a).inv.app E ≫
          (Scheme.Modules.pullback b).map φ ≫
          ((Scheme.Modules.pullbackComp b q).hom.app E ≫
            (Scheme.Modules.pullbackCongr hbq).hom.app E)) ≫
          ((Scheme.Modules.pullbackComp r a).inv.app E ≫
            (Scheme.Modules.pullback r).map φ ≫
            (Scheme.Modules.pullbackComp r q).hom.app E)) := by
  letI : ((Scheme.Modules.pullback q).obj E).IsQuasicoherent := hqE
  letI : ((Scheme.Modules.pullback (r ≫ q)).obj E).IsQuasicoherent := hF
  letI : ((Scheme.Modules.pullback (r ≫ a)).obj E).IsQuasicoherent := hFa
  set ψ' : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback q).obj E) ⟶
      (Scheme.Modules.pullback (r ≫ a)).obj E :=
    (Scheme.Modules.pullbackComp b q).hom.app E ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app E with hψ'def
  set ψ2 : (Scheme.Modules.pullback (r ≫ a)).obj E ⟶
      (Scheme.Modules.pullback (r ≫ q)).obj E :=
    (Scheme.Modules.pullbackComp r a).inv.app E ≫
      (Scheme.Modules.pullback r).map φ ≫
      (Scheme.Modules.pullbackComp r q).hom.app E with hψ2def
  set ψ1 : (Scheme.Modules.pullback (b ≫ a)).obj E ⟶
      (Scheme.Modules.pullback (r ≫ a)).obj E :=
    (Scheme.Modules.pullbackComp b a).inv.app E ≫
      (Scheme.Modules.pullback b).map φ ≫ ψ' with hψ1def
  set σ2 : (Scheme.Modules.pullback (𝟙 Z)).obj
        ((Scheme.Modules.pullback (r ≫ a)).obj E) ⟶
      (Scheme.Modules.pullback (r ≫ q)).obj E :=
    (Scheme.Modules.pullbackId Z).hom.app
        ((Scheme.Modules.pullback (r ≫ a)).obj E) ≫ ψ2 with hσ2def
  haveI : Epi ψ' := by rw [hψ'def]; infer_instance
  haveI : Epi ψ2 := by rw [hψ2def]; infer_instance
  haveI : Epi ψ1 := by rw [hψ1def]; infer_instance
  haveI : Epi σ2 := by rw [hσ2def]; infer_instance
  haveI : Epi ((Scheme.Modules.pullback b).map φ) := inferInstance
  haveI : Epi ((Scheme.Modules.pullback r).map φ) := inferInstance
  have hcongr_rfl : ∀ {W X : Scheme} (f : W ⟶ X) (M : X.Modules),
      (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := by
    intro W X f M
    simp [Scheme.Modules.pullbackCongr]
  have hid : ∀ {W X : Scheme} (f : W ⟶ X) (M : X.Modules),
      (Scheme.Modules.pullbackComp (𝟙 W) f).inv.app M ≫
        (Scheme.Modules.pullbackId W).hom.app ((Scheme.Modules.pullback f).obj M) =
      (Scheme.Modules.pullbackCongr (Category.id_comp f)).hom.app M := by
    intro W X f M
    have pg := NatTrans.congr_app (Scheme.Modules.pseudofunctor_right_unitality f) M
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.rightUnitor_hom_app] at pg
    simp only [Functor.comp_obj, eqToHom_app] at pg
    simpa [Scheme.Modules.pullbackCongr] using pg
  have heinvπ : e.inv ≫
        @Scheme.Modules.projectiveBundleπ Y ((Scheme.Modules.pullback q).obj E) hqE =
      Limits.pullback.snd E.projectiveBundleπ q := by
    rw [← heSnd, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hI : Limits.pullback.map E.projectiveBundleπ (r ≫ q) E.projectiveBundleπ q
          (𝟙 _) r (𝟙 _) (by simp) (by simp) ≫ e.inv ≫
        Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ =
      eF.inv ≫ Scheme.Modules.projectiveBundleMap (r ≫ a) E
        ((Scheme.Modules.pullback (r ≫ q)).obj E) ψ2 := by
    have hψ2' : ψ2 = ((Scheme.Modules.pullbackComp r a).inv.app E ≫
          (Scheme.Modules.pullback r).map φ ≫
          ((Scheme.Modules.pullbackComp r q).hom.app E ≫
            (Scheme.Modules.pullbackCongr (rfl : r ≫ q = r ≫ q)).hom.app E)) := by
      rw [hψ2def, hcongr_rfl, Category.comp_id]
    exact canonicalProjectiveBaseChange_naturality_mul q r r rfl a E hqE hF φ ψ2 hψ2'
      e heSnd heFst eF heFSnd heFFst
  have hmapr_snd : Limits.pullback.map E.projectiveBundleπ (r ≫ q)
        E.projectiveBundleπ q (𝟙 _) r (𝟙 _) (by simp) (by simp) ≫
        Limits.pullback.snd E.projectiveBundleπ q =
      Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ r := by
    rw [Limits.pullback.map, Limits.pullback.lift_snd]
  have hmapb_fst : Limits.pullback.map E.projectiveBundleπ (r ≫ a)
        E.projectiveBundleπ q (𝟙 _) b (𝟙 _) (by simp) (by simpa using hbq.symm) ≫
        Limits.pullback.fst E.projectiveBundleπ q =
      Limits.pullback.fst E.projectiveBundleπ (r ≫ a) := by
    rw [Limits.pullback.map, Limits.pullback.lift_fst, Category.comp_id]
  have hmapb_snd : Limits.pullback.map E.projectiveBundleπ (r ≫ a)
        E.projectiveBundleπ q (𝟙 _) b (𝟙 _) (by simp) (by simpa using hbq.symm) ≫
        Limits.pullback.snd E.projectiveBundleπ q =
      Limits.pullback.snd E.projectiveBundleπ (r ≫ a) ≫ b := by
    rw [Limits.pullback.map, Limits.pullback.lift_snd]
  have hIπ : (Limits.pullback.map E.projectiveBundleπ (r ≫ q) E.projectiveBundleπ q
          (𝟙 _) r (𝟙 _) (by simp) (by simp) ≫ e.inv ≫
        Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ) ≫
        E.projectiveBundleπ =
      Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ (r ≫ a) := by
    simp only [Category.assoc,
      Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ]
    rw [← Category.assoc e.inv, heinvπ]
    simp only [← Category.assoc, hmapr_snd]
  set J : Limits.pullback E.projectiveBundleπ (r ≫ q) ⟶
      Limits.pullback E.projectiveBundleπ (r ≫ a) :=
    Limits.pullback.lift
      (Limits.pullback.map E.projectiveBundleπ (r ≫ q) E.projectiveBundleπ q
          (𝟙 _) r (𝟙 _) (by simp) (by simp) ≫ e.inv ≫
        Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ)
      (Limits.pullback.snd E.projectiveBundleπ (r ≫ q)) hIπ with hJdef
  have hL_eq : L = J ≫ Limits.pullback.map E.projectiveBundleπ (r ≫ a)
      E.projectiveBundleπ q (𝟙 _) b (𝟙 _) (by simp) (by simpa using hbq.symm) := by
    apply Limits.pullback.hom_ext
    · rw [hLfst, Category.assoc J _ _, hmapb_fst, hJdef, Limits.pullback.lift_fst]
    · rw [hLsnd, Category.assoc, hmapb_snd, ← Category.assoc,
        hJdef, Limits.pullback.lift_snd]
  have hOuter : Limits.pullback.map E.projectiveBundleπ (r ≫ a)
        E.projectiveBundleπ q (𝟙 _) b (𝟙 _) (by simp) (by simpa using hbq.symm) ≫
        e.inv =
      eFa.inv ≫ Scheme.Modules.projectiveBundleMap b ((Scheme.Modules.pullback q).obj E)
        ((Scheme.Modules.pullback (r ≫ a)).obj E) ψ' := by
    apply (cancel_epi eFa.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply (cancel_mono e.hom).mp
    apply Limits.pullback.hom_ext
    · have hmod : (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
          𝟙 ((Scheme.Modules.pullback (r ≫ a)).obj E) =
        (Scheme.Modules.pullbackComp b q).inv.app E ≫
          (Scheme.Modules.pullback b).map
            (𝟙 ((Scheme.Modules.pullback q).obj E)) ≫ ψ' := by
        simp only [Category.comp_id, (Scheme.Modules.pullback b).map_id,
          Category.id_comp, hψ'def, Category.assoc, Iso.inv_hom_id_app_assoc]
        simp
      have hcomp : Scheme.Modules.projectiveBundleMap b
            ((Scheme.Modules.pullback q).obj E)
            ((Scheme.Modules.pullback (r ≫ a)).obj E) ψ' ≫
          Scheme.Modules.projectiveBundleMap q E
            ((Scheme.Modules.pullback q).obj E)
            (𝟙 ((Scheme.Modules.pullback q).obj E)) =
        Scheme.Modules.projectiveBundleMap (r ≫ a) E
          ((Scheme.Modules.pullback (r ≫ a)).obj E)
          (𝟙 ((Scheme.Modules.pullback (r ≫ a)).obj E)) := by
        haveI : Epi ((Scheme.Modules.pullbackComp b q).inv.app E ≫
            (Scheme.Modules.pullback b).map
              (𝟙 ((Scheme.Modules.pullback q).obj E)) ≫ ψ') := by
          rw [(Scheme.Modules.pullback b).map_id]; infer_instance
        rw [projectiveBundleMap_comp_pullback b q E
          ((Scheme.Modules.pullback q).obj E)
          ((Scheme.Modules.pullback (r ≫ a)).obj E)
          (𝟙 ((Scheme.Modules.pullback q).obj E)) ψ']
        exact (projectiveBundleMap_congr_pullback hbq
          (𝟙 ((Scheme.Modules.pullback (r ≫ a)).obj E)) _ hmod).symm
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_assoc, hmapb_fst, heFaFst, heFst, hcomp]
    · simp only [Category.assoc]
      rw [Iso.inv_hom_id_assoc, hmapb_snd,
        ← Category.assoc eFa.hom (Limits.pullback.snd E.projectiveBundleπ (r ≫ a)) b,
        heFaSnd, heSnd,
        Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ]
  have hJ : J ≫ eFa.inv = eF.inv ≫
      Scheme.Modules.projectiveBundleMap (𝟙 Z) ((Scheme.Modules.pullback (r ≫ a)).obj E)
        ((Scheme.Modules.pullback (r ≫ q)).obj E) σ2 := by
    apply (cancel_epi eF.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply (cancel_mono eFa.hom).mp
    apply Limits.pullback.hom_ext
    · have hmod : (Scheme.Modules.pullbackCongr
          (Category.id_comp (r ≫ a))).hom.app E ≫ ψ2 =
        (Scheme.Modules.pullbackComp (𝟙 Z) (r ≫ a)).inv.app E ≫
          (Scheme.Modules.pullback (𝟙 Z)).map
            (𝟙 ((Scheme.Modules.pullback (r ≫ a)).obj E)) ≫ σ2 := by
        simp only [hσ2def, (Scheme.Modules.pullback (𝟙 Z)).map_id,
          Category.id_comp, Category.comp_id, ← Category.assoc, hid, hcongr_rfl,
          Functor.comp_obj]
        simp [hid]
        rw [← Category.assoc ((Scheme.Modules.pullbackComp (𝟙 Z) (r ≫ a)).inv.app E)
          ((Scheme.Modules.pullbackId Z).hom.app _), hid]
        simp only [hcongr_rfl, Category.id_comp]
      have hcomp : Scheme.Modules.projectiveBundleMap (𝟙 Z)
            ((Scheme.Modules.pullback (r ≫ a)).obj E)
            ((Scheme.Modules.pullback (r ≫ q)).obj E) σ2 ≫
          Scheme.Modules.projectiveBundleMap (r ≫ a) E
            ((Scheme.Modules.pullback (r ≫ a)).obj E)
            (𝟙 ((Scheme.Modules.pullback (r ≫ a)).obj E)) =
        Scheme.Modules.projectiveBundleMap (r ≫ a) E
          ((Scheme.Modules.pullback (r ≫ q)).obj E) ψ2 := by
        haveI : Epi ((Scheme.Modules.pullbackComp (𝟙 Z) (r ≫ a)).inv.app E ≫
            (Scheme.Modules.pullback (𝟙 Z)).map
              (𝟙 ((Scheme.Modules.pullback (r ≫ a)).obj E)) ≫ σ2) := by
          rw [(Scheme.Modules.pullback (𝟙 Z)).map_id]; infer_instance
        rw [projectiveBundleMap_comp_pullback (𝟙 Z) (r ≫ a) E
          ((Scheme.Modules.pullback (r ≫ a)).obj E)
          ((Scheme.Modules.pullback (r ≫ q)).obj E)
          (𝟙 ((Scheme.Modules.pullback (r ≫ a)).obj E)) σ2]
        exact (projectiveBundleMap_congr_pullback
          (Category.id_comp (r ≫ a)) ψ2 _ hmod).symm
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_assoc, hJdef, Limits.pullback.lift_fst, hI,
        Iso.hom_inv_id_assoc, heFaFst, hcomp]
    · simp only [Category.assoc]
      rw [Iso.inv_hom_id_assoc, hJdef, Limits.pullback.lift_snd, heFSnd, heFaSnd,
        Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ,
        Category.comp_id]
  have hcomp3 : Scheme.Modules.projectiveBundleMap b
        ((Scheme.Modules.pullback q).obj E)
        ((Scheme.Modules.pullback (r ≫ a)).obj E) ψ' ≫
      Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ =
    Scheme.Modules.projectiveBundleMap (b ≫ a) E
      ((Scheme.Modules.pullback (r ≫ a)).obj E) ψ1 :=
    projectiveBundleMap_comp_pullback b a E ((Scheme.Modules.pullback q).obj E)
      ((Scheme.Modules.pullback (r ≫ a)).obj E) φ ψ'
  calc L ≫ e.inv ≫ Scheme.Modules.projectiveBundleMap a E
          ((Scheme.Modules.pullback q).obj E) φ
      = J ≫ Limits.pullback.map E.projectiveBundleπ (r ≫ a)
          E.projectiveBundleπ q (𝟙 _) b (𝟙 _) (by simp)
          (by simpa using hbq.symm) ≫ e.inv ≫
        Scheme.Modules.projectiveBundleMap a E
          ((Scheme.Modules.pullback q).obj E) φ := by
        rw [hL_eq]; simp only [Category.assoc]
    _ = J ≫ eFa.inv ≫ Scheme.Modules.projectiveBundleMap b
          ((Scheme.Modules.pullback q).obj E)
          ((Scheme.Modules.pullback (r ≫ a)).obj E) ψ' ≫
        Scheme.Modules.projectiveBundleMap a E
          ((Scheme.Modules.pullback q).obj E) φ := by
        rw [← Category.assoc _ e.inv, hOuter,
          Category.assoc eFa.inv
            (Scheme.Modules.projectiveBundleMap b
              ((Scheme.Modules.pullback q).obj E)
              ((Scheme.Modules.pullback (r ≫ a)).obj E) ψ')
            (Scheme.Modules.projectiveBundleMap a E
              ((Scheme.Modules.pullback q).obj E) φ)]
    _ = J ≫ eFa.inv ≫ Scheme.Modules.projectiveBundleMap (b ≫ a) E
          ((Scheme.Modules.pullback (r ≫ a)).obj E) ψ1 := by
        rw [hcomp3]
    _ = eF.inv ≫ Scheme.Modules.projectiveBundleMap (𝟙 Z)
          ((Scheme.Modules.pullback (r ≫ a)).obj E)
          ((Scheme.Modules.pullback (r ≫ q)).obj E) σ2 ≫
        Scheme.Modules.projectiveBundleMap (b ≫ a) E
          ((Scheme.Modules.pullback (r ≫ a)).obj E) ψ1 := by
        rw [← Category.assoc J eFa.inv, hJ, Category.assoc]
    _ = eF.inv ≫ Scheme.Modules.projectiveBundleMap (b ≫ a) E
          ((Scheme.Modules.pullback (r ≫ q)).obj E) (ψ1 ≫ ψ2) := by
        rw [projectiveBundleMap_comp_pullback (𝟙 Z) (b ≫ a) E
          ((Scheme.Modules.pullback (r ≫ a)).obj E)
          ((Scheme.Modules.pullback (r ≫ q)).obj E) ψ1 σ2]
        have hnat : (Scheme.Modules.pullback (𝟙 Z)).map ψ1 ≫
              (Scheme.Modules.pullbackId Z).hom.app
                ((Scheme.Modules.pullback (r ≫ a)).obj E) =
            (Scheme.Modules.pullbackId Z).hom.app
              ((Scheme.Modules.pullback (b ≫ a)).obj E) ≫ ψ1 :=
          (Scheme.Modules.pullbackId Z).hom.naturality ψ1
        have hnat2 : (Scheme.Modules.pullback (𝟙 Z)).map ψ1 ≫
              (Scheme.Modules.pullbackId Z).hom.app
                ((Scheme.Modules.pullback (r ≫ a)).obj E) ≫ ψ2 =
            (Scheme.Modules.pullbackId Z).hom.app
              ((Scheme.Modules.pullback (b ≫ a)).obj E) ≫ ψ1 ≫ ψ2 := by
          rw [← Category.assoc ((Scheme.Modules.pullback (𝟙 Z)).map ψ1)
              ((Scheme.Modules.pullbackId Z).hom.app _), hnat,
            Category.assoc]
        have hmod : (Scheme.Modules.pullbackCongr
              (Category.id_comp (b ≫ a))).hom.app E ≫ (ψ1 ≫ ψ2) =
            (Scheme.Modules.pullbackComp (𝟙 Z) (b ≫ a)).inv.app E ≫
              (Scheme.Modules.pullback (𝟙 Z)).map ψ1 ≫ σ2 := by
          rw [hσ2def, hnat2, ← Category.assoc
            ((Scheme.Modules.pullbackComp (𝟙 Z) (b ≫ a)).inv.app E)
            ((Scheme.Modules.pullbackId Z).hom.app _), hid]
        exact congrArg (fun t => eF.inv ≫ t)
          (projectiveBundleMap_congr_pullback (Category.id_comp (b ≫ a))
            (ψ1 ≫ ψ2) _ hmod).symm

set_option backward.isDefEq.respectTransparency false in
/-- The module cocycle gives the projective-bundle comparison of the two action
routes. Let `a, q : Y ⟶ X` and `m, b, r : Z ⟶ Y` satisfy `m ≫ a = b ≫ a`,
`b ≫ q = r ≫ a` and `m ≫ q = r ≫ q`, and let `φ : a^*E ≅ q^*E` be an isomorphism
whose pullback along `m` equals its pullback along `b` followed by its pullback
along `r` (the cocycle equation in the flat form of
`CoherentLinearizationGeneral.cocycle`). Let `e` be the canonical comparison of
`P(q^*E)` with the pullback of `P_X(E)` along `q`. Then the map `mapMul` of
pullbacks along `m` and the map `Lmap` (first component the `r`-pullback map
followed by `e⁻¹` and the projective-bundle morphism of `φ`, second component
the second projection followed by `b`) agree after `e⁻¹` and the
projective-bundle morphism of `φ`. -/
private lemma projectiveActionMapComparison
    {X Y Z : Scheme} {a q : Y ⟶ X} {m b r : Z ⟶ Y}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    {E : X.Modules} [E.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E)
    (hcocycle :
      (Scheme.Modules.pullbackComp m a).inv.app E ≫
        (Scheme.Modules.pullback m).map φ.hom ≫
        (Scheme.Modules.pullbackComp m q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hmq).hom.app E =
      (Scheme.Modules.pullbackCongr hma).hom.app E ≫
        (Scheme.Modules.pullbackComp b a).inv.app E ≫
        (Scheme.Modules.pullback b).map φ.hom ≫
        (Scheme.Modules.pullbackComp b q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
        (Scheme.Modules.pullbackComp r a).inv.app E ≫
        (Scheme.Modules.pullback r).map φ.hom ≫
        (Scheme.Modules.pullbackComp r q).hom.app E)
    (hqE : ((Scheme.Modules.pullback q).obj E).IsQuasicoherent)
    (e : @Scheme.Modules.projectiveBundle Y ((Scheme.Modules.pullback q).obj E) hqE ≅
      Limits.pullback E.projectiveBundleπ q)
    (heSnd : e.hom ≫ Limits.pullback.snd E.projectiveBundleπ q =
      @Scheme.Modules.projectiveBundleπ Y ((Scheme.Modules.pullback q).obj E) hqE)
    (heFst : e.hom ≫ Limits.pullback.fst E.projectiveBundleπ q =
      Scheme.Modules.projectiveBundleMap q E ((Scheme.Modules.pullback q).obj E)
        (𝟙 ((Scheme.Modules.pullback q).obj E)))
    (mapMul : Limits.pullback E.projectiveBundleπ (r ≫ q) ⟶
      Limits.pullback E.projectiveBundleπ q)
    (hmapMul_fst : mapMul ≫ Limits.pullback.fst E.projectiveBundleπ q =
      Limits.pullback.fst E.projectiveBundleπ (r ≫ q))
    (hmapMul_snd : mapMul ≫ Limits.pullback.snd E.projectiveBundleπ q =
      Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ m)
    (mapr : Limits.pullback E.projectiveBundleπ (r ≫ q) ⟶
      Limits.pullback E.projectiveBundleπ q)
    (hmapr_fst : mapr ≫ Limits.pullback.fst E.projectiveBundleπ q =
      Limits.pullback.fst E.projectiveBundleπ (r ≫ q))
    (hmapr_snd : mapr ≫ Limits.pullback.snd E.projectiveBundleπ q =
      Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ r)
    (Lmap : Limits.pullback E.projectiveBundleπ (r ≫ q) ⟶
      Limits.pullback E.projectiveBundleπ q)
    (hLfst : Lmap ≫ Limits.pullback.fst E.projectiveBundleπ q =
      mapr ≫ e.inv ≫
        Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ.hom)
    (hLsnd : Lmap ≫ Limits.pullback.snd E.projectiveBundleπ q =
      Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ b) :
    mapMul ≫ e.inv ≫
        Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ.hom =
      Lmap ≫ e.inv ≫
        Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E) φ.hom := by
  have : Epi φ.hom := inferInstance
  have hmapMul : mapMul = Limits.pullback.map E.projectiveBundleπ (r ≫ q)
      E.projectiveBundleπ q (𝟙 _) m (𝟙 _) (by simp) (by simpa using hmq.symm) := by
    apply Limits.pullback.hom_ext
    · rw [hmapMul_fst, Limits.pullback.map, Limits.pullback.lift_fst, Category.comp_id]
    · rw [hmapMul_snd, Limits.pullback.map, Limits.pullback.lift_snd]
  have hmapr : mapr = Limits.pullback.map E.projectiveBundleπ (r ≫ q)
      E.projectiveBundleπ q (𝟙 _) r (𝟙 _) (by simp) (by simp) := by
    apply Limits.pullback.hom_ext
    · rw [hmapr_fst, Limits.pullback.map, Limits.pullback.lift_fst, Category.comp_id]
    · rw [hmapr_snd, Limits.pullback.map, Limits.pullback.lift_snd]
  rw [hmapr] at hLfst
  obtain ⟨hF, eF, ⟨heFSnd, heFChart⟩, -⟩ :=
    existsUnique_projectiveBundleBaseChange_chartCanonical (r ≫ q) E
      ((Scheme.Modules.pullback (r ≫ q)).obj E) (Iso.refl _)
  obtain ⟨hFa, eFa, ⟨heFaSnd, heFaChart⟩, -⟩ :=
    existsUnique_projectiveBundleBaseChange_chartCanonical (r ≫ a) E
      ((Scheme.Modules.pullback (r ≫ a)).obj E) (Iso.refl _)
  have heFFst := canonicalProjectiveBaseChange_hom_fst (r ≫ q) E hF eF heFChart
  have heFaFst := canonicalProjectiveBaseChange_hom_fst (r ≫ a) E hFa eFa heFaChart
  have hTwo := projectiveTwoActionFactorization q a b r hbq E hqE hF hFa φ.hom
    e heSnd heFst eF heFSnd heFFst eFa heFaSnd heFaFst Lmap hLfst hLsnd
  have hMul := canonicalProjectiveBaseChange_naturality_mul q m r hmq a E hqE hF φ.hom
    ((Scheme.Modules.pullbackComp m a).inv.app E ≫
      (Scheme.Modules.pullback m).map φ.hom ≫
      ((Scheme.Modules.pullbackComp m q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hmq).hom.app E)) rfl
    e heSnd heFst eF heFSnd heFFst
  have hg : (Scheme.Modules.pullbackCongr hma).hom.app E ≫
      (((Scheme.Modules.pullbackComp b a).inv.app E ≫
          (Scheme.Modules.pullback b).map φ.hom ≫
          ((Scheme.Modules.pullbackComp b q).hom.app E ≫
            (Scheme.Modules.pullbackCongr hbq).hom.app E)) ≫
        ((Scheme.Modules.pullbackComp r a).inv.app E ≫
          (Scheme.Modules.pullback r).map φ.hom ≫
          (Scheme.Modules.pullbackComp r q).hom.app E)) =
      (Scheme.Modules.pullbackComp m a).inv.app E ≫
        (Scheme.Modules.pullback m).map φ.hom ≫
        ((Scheme.Modules.pullbackComp m q).hom.app E ≫
          (Scheme.Modules.pullbackCongr hmq).hom.app E) := by
    simp only [Category.assoc]
    exact hcocycle.symm
  rw [hmapMul, hMul, hTwo, projectiveBundleMap_congr_pullback hma _ _ hg]

set_option backward.isDefEq.respectTransparency false in
/-- For the canonical projective-bundle action `HodgeAtoms.inducedProjectiveBundleActionGeneral`
induced by a coherent linearization `L` of a coherent sheaf `E`, using the cocycle
equation supplied by `L` (`L.cocycle`),
the induced action morphism `smul : G ⊗ P_over ⟶ P_over` on the native `Over S`
carrier `P_over = Over.mk (E.projectiveBundleπ ≫ p)` satisfies the action
associativity law on `(G ⊗ G) ⊗ Over.mk (E.projectiveBundleπ ≫ p)`: the action
along multiplication `(μ[G] ▷ P_over) ≫ smul` equals the iterated action
`(α_ G G P_over).hom ≫ (G ◁ smul) ≫ smul` obtained by applying the induced
projective-bundle action twice after the native monoidal associator. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_associativity"]
lemma projectiveActionAssociativity
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (hE : SheafOfModules.IsCoherent E)
    (L : @CoherentLinearizationGeneral S G inferInstance X p inferInstance E) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    letI : E.IsQuasicoherent :=
      (by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
    let act1 := inducedProjectiveBundleActionGeneral p E L
    let hover : act1 ≫ E.projectiveBundleπ =
        Limits.pullback.snd E.projectiveBundleπ q ≫ a := by
      obtain ⟨_, _, _, _, _, hover, _⟩ := inducedProjectiveBundleActionSpec p E hE L
      exact hover
    let P_over : Over S := Over.mk (E.projectiveBundleπ ≫ p)
    let π_over : P_over ⟶ Over.mk p := Over.homMk E.projectiveBundleπ rfl
    let hpb : (Over.forget S).map (snd G P_over) ≫ E.projectiveBundleπ =
        (Over.forget S).map (G ◁ π_over) ≫ q := by
      change (snd G P_over ≫ π_over).left = ((G ◁ π_over) ≫ snd G (Over.mk p)).left
      rw [whiskerLeft_snd]
    let act : (Over.forget S).obj (G ⊗ P_over) ⟶ E.projectiveBundle :=
      Limits.pullback.lift
        ((Over.forget S).map (snd G P_over))
        ((Over.forget S).map (G ◁ π_over))
        hpb ≫ act1
    let hact_over : act ≫ (E.projectiveBundleπ ≫ p) = (G ⊗ P_over).hom := by
      calc
        act ≫ (E.projectiveBundleπ ≫ p)
            = Limits.pullback.lift
                ((Over.forget S).map (snd G P_over))
                ((Over.forget S).map (G ◁ π_over))
                hpb ≫ (act1 ≫ E.projectiveBundleπ) ≫ p := by
              simp only [act, Category.assoc]
        _ = (Limits.pullback.lift
                ((Over.forget S).map (snd G P_over))
                ((Over.forget S).map (G ◁ π_over))
                hpb ≫ Limits.pullback.snd E.projectiveBundleπ q) ≫ (a ≫ p) := by
              rw [hover]
              simp only [Category.assoc]
        _ = (Over.forget S).map (G ◁ π_over) ≫ (G ⊗ Over.mk p).hom := by
              rw [Limits.pullback.lift_snd]
              congr 1
              exact Over.w (ModObj.smul (M := G) (X := Over.mk p))
        _ = (G ⊗ P_over).hom := Over.w (G ◁ π_over)
    let smul : G ⊗ P_over ⟶ P_over := Over.homMk act hact_over
    (μ[G] ▷ P_over) ≫ smul = (α_ G G P_over).hom ≫ (G ◁ smul) ≫ smul := by
  have h := L.cocycle
  extract_lets at h
  rename_i a q m b r hma hbq hmq
  intro a' q' act1 hover P_over π_over hpb act hact_over smul
  have : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  obtain ⟨hqE, e, heSnd, heChart, hact_spec, -, -⟩ :=
    inducedProjectiveBundleActionSpec p E hE L
  have heFst : e.hom ≫ Limits.pullback.fst E.projectiveBundleπ q =
      Scheme.Modules.projectiveBundleMap q E ((Scheme.Modules.pullback q).obj E)
        (𝟙 ((Scheme.Modules.pullback q).obj E)) :=
    canonicalProjectiveBaseChange_hom_fst q E hqE e heChart
  have hcmp := projectiveActionMapComparison hma hbq hmq L.pullbackIso h
  have hact1 : act1 = e.inv ≫
      Scheme.Modules.projectiveBundleMap a E ((Scheme.Modules.pullback q).obj E)
        L.pullbackIso.hom := hact_spec
  have hover' : act1 ≫ E.projectiveBundleπ =
      Limits.pullback.snd E.projectiveBundleπ q ≫ a := hover
  have hsnd : r ≫ q = (snd (G ⊗ G) (Over.mk p)).left := by
    change (((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p)) ≫
      snd G (Over.mk p)).left = _
    rw [Category.assoc, associator_hom_snd_snd]
  have hcompat : (snd (G ⊗ G) P_over).left ≫ E.projectiveBundleπ =
      ((G ⊗ G) ◁ π_over).left ≫ (r ≫ q) := by
    rw [hsnd, Over.snd_left, Over.snd_left]
    exact (Over.whiskerLeft_left_snd π_over).symm
  obtain ⟨incl, hincl_fst, hincl_snd⟩ : ∃ f : ((G ⊗ G) ⊗ P_over).left ⟶
      Limits.pullback E.projectiveBundleπ (r ≫ q),
      f ≫ Limits.pullback.fst E.projectiveBundleπ (r ≫ q) = (snd (G ⊗ G) P_over).left ∧
      f ≫ Limits.pullback.snd E.projectiveBundleπ (r ≫ q) = ((G ⊗ G) ◁ π_over).left :=
    ⟨Limits.pullback.lift _ _ hcompat, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  have hwMul : Limits.pullback.fst E.projectiveBundleπ (r ≫ q) ≫ E.projectiveBundleπ =
      (Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ m) ≫ q := by
    rw [Limits.pullback.condition, Category.assoc, hmq]
  obtain ⟨mapMul, hmapMul_fst, hmapMul_snd⟩ : ∃ f : Limits.pullback E.projectiveBundleπ (r ≫ q) ⟶
      Limits.pullback E.projectiveBundleπ q,
      f ≫ Limits.pullback.fst E.projectiveBundleπ q =
        Limits.pullback.fst E.projectiveBundleπ (r ≫ q) ∧
      f ≫ Limits.pullback.snd E.projectiveBundleπ q =
        Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ m :=
    ⟨Limits.pullback.lift _ _ hwMul, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  have hwr : Limits.pullback.fst E.projectiveBundleπ (r ≫ q) ≫ E.projectiveBundleπ =
      (Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ r) ≫ q := by
    rw [Limits.pullback.condition, Category.assoc]
  obtain ⟨mapr, hmapr_fst, hmapr_snd⟩ : ∃ f : Limits.pullback E.projectiveBundleπ (r ≫ q) ⟶
      Limits.pullback E.projectiveBundleπ q,
      f ≫ Limits.pullback.fst E.projectiveBundleπ q =
        Limits.pullback.fst E.projectiveBundleπ (r ≫ q) ∧
      f ≫ Limits.pullback.snd E.projectiveBundleπ q =
        Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ r :=
    ⟨Limits.pullback.lift _ _ hwr, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  have hwL : (mapr ≫ act1) ≫ E.projectiveBundleπ =
      (Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ b) ≫ q := by
    rw [Category.assoc, hover', ← Category.assoc, hmapr_snd, Category.assoc,
      Category.assoc, hbq]
  obtain ⟨Lmap, hL_fst, hL_snd⟩ : ∃ f : Limits.pullback E.projectiveBundleπ (r ≫ q) ⟶
      Limits.pullback E.projectiveBundleπ q,
      f ≫ Limits.pullback.fst E.projectiveBundleπ q = mapr ≫ act1 ∧
      f ≫ Limits.pullback.snd E.projectiveBundleπ q =
        Limits.pullback.snd E.projectiveBundleπ (r ≫ q) ≫ b :=
    ⟨Limits.pullback.lift _ _ hwL, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  let liftP : (Over.forget S).obj (G ⊗ P_over) ⟶ Limits.pullback E.projectiveBundleπ q :=
    Limits.pullback.lift ((Over.forget S).map (snd G P_over))
      ((Over.forget S).map (G ◁ π_over)) hpb
  have hlift_fst : liftP ≫ Limits.pullback.fst E.projectiveBundleπ q =
      (Over.forget S).map (snd G P_over) := Limits.pullback.lift_fst _ _ _
  have hlift_snd : liftP ≫ Limits.pullback.snd E.projectiveBundleπ q =
      (Over.forget S).map (G ◁ π_over) := Limits.pullback.lift_snd _ _ _
  have hMulLift : (μ[G] ▷ P_over).left ≫ liftP = incl ≫ mapMul :=
    projectiveActionMulLift p π_over q r hlift_fst hlift_snd hincl_fst hincl_snd
      hmapMul_fst hmapMul_snd
  have hReLift : (α_ G G P_over).hom.left ≫ (G ◁ smul).left ≫ liftP = incl ≫ Lmap :=
    projectiveActionReassocLift p π_over q hlift_fst hlift_snd hover smul rfl r b rfl rfl
      hincl_fst hincl_snd hmapr_fst hmapr_snd hL_fst hL_snd
  have hC : mapMul ≫ act1 = Lmap ≫ act1 := by
    rw [hact1] at hL_fst ⊢
    exact hcmp hqE e heSnd heFst mapMul hmapMul_fst hmapMul_snd mapr hmapr_fst hmapr_snd
      Lmap hL_fst hL_snd
  have hLeft : (μ[G] ▷ P_over).left ≫ liftP ≫ act1 = incl ≫ mapMul ≫ act1 := by
    rw [← Category.assoc, hMulLift, Category.assoc]
  have hRight : (α_ G G P_over).hom.left ≫ (G ◁ smul).left ≫ liftP ≫ act1 =
      incl ≫ Lmap ≫ act1 := by
    rw [← Category.assoc (G ◁ smul).left, ← Category.assoc, hReLift, Category.assoc]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, Over.comp_left]
  change (μ[G] ▷ P_over).left ≫ liftP ≫ act1 =
    (α_ G G P_over).hom.left ≫ (G ◁ smul).left ≫ liftP ≫ act1
  rw [hLeft, hRight, hC]

end HodgeAtoms
