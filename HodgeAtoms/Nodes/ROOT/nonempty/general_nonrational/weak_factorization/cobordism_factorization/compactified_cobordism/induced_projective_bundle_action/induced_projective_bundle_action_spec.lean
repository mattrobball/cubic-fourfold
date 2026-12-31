module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- Specification of the induced projective-bundle action. The action map
`inducedProjectiveBundleActionGeneral` lies over the native action `a`; the
chart-normalized comparison `e` from the projective bundle of the pullback
module to the pullback of the projective bundle has the canonical affine chart
formula (pullback and restriction of sections, with the identity identification
of the pullback module); and the action map is the composite of `e.inv` with
the existing projective-bundle map induced by the linearization `L`, whose
affine charts are given by pulling sections back along `a`, restricting, and
applying `L`, with spanning image. These chart formulas specify the chosen
global action map through its affine charts. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.induced_projective_bundle_action_spec"]
theorem inducedProjectiveBundleActionSpec
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (hE : SheafOfModules.IsCoherent E)
    (L : @CoherentLinearizationGeneral S G inferInstance X p inferInstance E) :
    ∃ (hqE : ((Scheme.Modules.pullback
        ((Over.forget S).map (snd G (Over.mk p)))).obj E).IsQuasicoherent)
      (e : @Scheme.Modules.projectiveBundle _
          ((Scheme.Modules.pullback
            ((Over.forget S).map (snd G (Over.mk p)))).obj E) hqE ≅
        pullback (@Scheme.Modules.projectiveBundleπ X E
            ((by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)))
          ((Over.forget S).map (snd G (Over.mk p)))),
      (e.hom ≫ pullback.snd (@Scheme.Modules.projectiveBundleπ X E
            ((by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)))
          ((Over.forget S).map (snd G (Over.mk p))) =
        @Scheme.Modules.projectiveBundleπ _
          ((Scheme.Modules.pullback
            ((Over.forget S).map (snd G (Over.mk p)))).obj E) hqE) ∧
      (∀ (U : X.affineOpens)
          (V : ((Over.forget S).obj (G ⊗ Over.mk p)).affineOpens)
          (hVU : (V : ((Over.forget S).obj (G ⊗ Over.mk p)).Opens) ≤
            ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ (U : X.Opens)),
        ∃ sectionMap : Γ(E, (U : X.Opens)) →ₛₗ[
            (((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map
              (homOfLE hVU).op).hom.comp
              (((Over.forget S).map (snd G (Over.mk p))).app (U : X.Opens)).hom]
            Γ((Scheme.Modules.pullback
              ((Over.forget S).map (snd G (Over.mk p)))).obj E,
              (V : ((Over.forget S).obj (G ⊗ Over.mk p)).Opens)),
          (∀ s, sectionMap s =
            ((Iso.refl ((Scheme.Modules.pullback
              ((Over.forget S).map (snd G (Over.mk p)))).obj E)).inv.app
              (V : ((Over.forget S).obj (G ⊗ Over.mk p)).Opens))
              (((Scheme.Modules.pullback
                ((Over.forget S).map (snd G (Over.mk p)))).obj E).presheaf.map
                (homOfLE hVU).op
                (((Scheme.Modules.pullbackPushforwardAdjunction
                  ((Over.forget S).map (snd G (Over.mk p)))).unit.app E).app
                  (U : X.Opens) s))) ∧
          ∃ hspan : Submodule.span
              (Γ((Over.forget S).obj (G ⊗ Over.mk p),
                (V : ((Over.forget S).obj (G ⊗ Over.mk p)).Opens)))
              (Set.range sectionMap) = ⊤,
            colimit.ι (@projectiveBundleGluingData _
                ((Scheme.Modules.pullback
                  ((Over.forget S).map (snd G (Over.mk p)))).obj E) hqE).functor V ≫
                e.hom ≫ pullback.fst (@Scheme.Modules.projectiveBundleπ X E
                  ((by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)))
                ((Over.forget S).map (snd G (Over.mk p))) =
              affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map
                    (homOfLE hVU).op).hom.comp
                    (((Over.forget S).map (snd G (Over.mk p))).app (U : X.Opens)).hom))
                sectionMap hspan ≫
              colimit.ι (@projectiveBundleGluingData X E
                  ((by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E))).functor U) ∧
      (inducedProjectiveBundleActionGeneral p E L =
        e.inv ≫ @AlgebraicGeometry.Scheme.Modules.projectiveBundleMap X
          ((Over.forget S).obj (G ⊗ Over.mk p))
          ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) E
          ((Scheme.Modules.pullback
            ((Over.forget S).map (snd G (Over.mk p)))).obj E)
          ((by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)) hqE
          L.pullbackIso.hom inferInstance) ∧
      (inducedProjectiveBundleActionGeneral p E L ≫
          @Scheme.Modules.projectiveBundleπ X E
            ((by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)) =
        pullback.snd (@Scheme.Modules.projectiveBundleπ X E
            ((by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)))
          ((Over.forget S).map (snd G (Over.mk p))) ≫
          (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) ∧
      (∀ (U : X.affineOpens)
          (V : ((Over.forget S).obj (G ⊗ Over.mk p)).affineOpens)
          (hVU : (V : ((Over.forget S).obj (G ⊗ Over.mk p)).Opens) ≤
            ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ
              (U : X.Opens)),
        ∃ sectionMap : Γ(E, (U : X.Opens)) →ₛₗ[
            (((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map
              (homOfLE hVU).op).hom.comp
              (((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))).app
                (U : X.Opens)).hom]
            Γ((Scheme.Modules.pullback
              ((Over.forget S).map (snd G (Over.mk p)))).obj E,
              (V : ((Over.forget S).obj (G ⊗ Over.mk p)).Opens)),
          (∀ s, sectionMap s =
            (L.pullbackIso.hom.app (V : ((Over.forget S).obj (G ⊗ Over.mk p)).Opens))
              (((Scheme.Modules.pullback
                ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))).obj E).presheaf.map
                (homOfLE hVU).op
                (((Scheme.Modules.pullbackPushforwardAdjunction
                  ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))).unit.app E).app
                  (U : X.Opens) s))) ∧
          ∃ hspan : Submodule.span
              (Γ((Over.forget S).obj (G ⊗ Over.mk p),
                (V : ((Over.forget S).obj (G ⊗ Over.mk p)).Opens)))
              (Set.range sectionMap) = ⊤,
            colimit.ι (@projectiveBundleGluingData _
                ((Scheme.Modules.pullback
                  ((Over.forget S).map (snd G (Over.mk p)))).obj E) hqE).functor V ≫
                @AlgebraicGeometry.Scheme.Modules.projectiveBundleMap X
                  ((Over.forget S).obj (G ⊗ Over.mk p))
                  ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) E
                  ((Scheme.Modules.pullback
                    ((Over.forget S).map (snd G (Over.mk p)))).obj E)
                  ((by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)) hqE
                  L.pullbackIso.hom inferInstance =
              affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map
                    (homOfLE hVU).op).hom.comp
                    (((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))).app
                      (U : X.Opens)).hom))
                sectionMap hspan ≫
              colimit.ι (@projectiveBundleGluingData X E
                  ((by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E))).functor U) := by
  haveI : SheafOfModules.IsCoherent E := hE
  letI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  obtain ⟨hqE, e, hπ, hchart, heq⟩ :=
    inducedProjectiveBundleActionGeneral_comparison_eq p E L
  haveI : ((Scheme.Modules.pullback
      ((Over.forget S).map (snd G (Over.mk p)))).obj E).IsQuasicoherent := hqE
  refine ⟨hqE, e, hπ, hchart, heq, ?_, ?_⟩
  · have hover : e.inv ≫ @Scheme.Modules.projectiveBundleπ _
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj E) hqE =
      pullback.snd E.projectiveBundleπ
        ((Over.forget S).map (snd G (Over.mk p))) := by
      rw [← hπ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have h2 := congrArg
      (· ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) hover
    rw [heq, Category.assoc,
      AlgebraicGeometry.Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ
        ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) E
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj E)
        L.pullbackIso.hom,
      ← Category.assoc]
    exact h2
  · intro U V hVU
    obtain ⟨m, hm, hspan, hchartEq⟩ :=
      AlgebraicGeometry.Scheme.Modules.projectiveBundleMap_chart
        ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) E
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj E)
        L.pullbackIso.hom U V hVU
    refine ⟨m, ?_, hspan, hchartEq⟩
    intro s
    rw [hm s, AlgebraicGeometry.Scheme.Hom.pullbackSectionsLE_apply,
      AlgebraicGeometry.Scheme.Hom.pullbackSections_apply]

end HodgeAtoms

end
