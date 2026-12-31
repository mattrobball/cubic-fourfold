module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- The comparison used in the definition of
`inducedProjectiveBundleActionGeneral`, packaged with its defining equation:
for the projection `q : G ×_S X → X` and `qE = q^*E`, the canonical
chart-normalized comparison `e : P(qE) ≅ P(E) ×_X (G ×_S X)` (the
`Classical.choose` witness of
`existsUnique_projectiveBundleBaseChange_chartCanonical q E qE (Iso.refl qE)`)
lies over the projection, has the pullback-restriction affine chart formula,
and the induced action map is `e.inv` followed by the projective-bundle map
induced by the linearization. -/
theorem inducedProjectiveBundleActionGeneral_comparison_eq
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) [instE : E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G) p E) :
    ∃ (hqE : ((Scheme.Modules.pullback
        ((Over.forget S).map (snd G (Over.mk p)))).obj E).IsQuasicoherent)
      (e : @Scheme.Modules.projectiveBundle _
          ((Scheme.Modules.pullback
            ((Over.forget S).map (snd G (Over.mk p)))).obj E) hqE ≅
        pullback (@Scheme.Modules.projectiveBundleπ X E instE)
          ((Over.forget S).map (snd G (Over.mk p)))),
      (e.hom ≫ pullback.snd (@Scheme.Modules.projectiveBundleπ X E instE)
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
                e.hom ≫ pullback.fst (@Scheme.Modules.projectiveBundleπ X E instE)
                ((Over.forget S).map (snd G (Over.mk p))) =
              affineProjectiveBundle.mapHom
                (CommRingCat.ofHom
                  ((((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map
                    (homOfLE hVU).op).hom.comp
                    (((Over.forget S).map (snd G (Over.mk p))).app (U : X.Opens)).hom))
                sectionMap hspan ≫
              colimit.ι (@projectiveBundleGluingData X E instE).functor U) ∧
      (inducedProjectiveBundleActionGeneral p E L =
        e.inv ≫ @AlgebraicGeometry.Scheme.Modules.projectiveBundleMap X
          ((Over.forget S).obj (G ⊗ Over.mk p))
          ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) E
          ((Scheme.Modules.pullback
            ((Over.forget S).map (snd G (Over.mk p)))).obj E)
          instE hqE
          L.pullbackIso.hom inferInstance) := by
  let q := (Over.forget S).map (snd G (Over.mk p))
  let qE := (Scheme.Modules.pullback q).obj E
  have hComparison :=
    HodgeAtoms.existsUnique_projectiveBundleBaseChange_chartCanonical
      q E qE (Iso.refl qE)
  let hqE : qE.IsQuasicoherent := Classical.choose hComparison
  let e := Classical.choose
    (ExistsUnique.exists (Classical.choose_spec hComparison))
  have he := Classical.choose_spec
    (ExistsUnique.exists (Classical.choose_spec hComparison))
  refine ⟨hqE, e, he.1, he.2, ?_⟩
  rfl

end HodgeAtoms

end
