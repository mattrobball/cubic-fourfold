module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.canonical_projective_basechange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The first projection of the chart-normalized comparison is the canonical
bundle map.  Characterize the pullback iso of that map by the same charts. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.canonical_comparison_fst"]
theorem chartComparison_fst {X Y : Scheme} (f : Y ⟶ X)
    (F : X.Modules) [F.IsQuasicoherent] (G : Y.Modules) [G.IsQuasicoherent]
    (φ : G ≅ (Scheme.Modules.pullback f).obj F)
    (e : G.projectiveBundle ≅ pullback F.projectiveBundleπ f)
    (hπ : e.hom ≫ pullback.snd F.projectiveBundleπ f = G.projectiveBundleπ)
    (hc : ∀ (U : X.affineOpens) (V : Y.affineOpens)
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
                colimit.ι (projectiveBundleGluingData F).functor U) :
    e.hom ≫ pullback.fst F.projectiveBundleπ f =
      Scheme.Modules.projectiveBundleMap f F G φ.inv := by
  obtain ⟨_, hu⟩ := existsUnique_projectiveBundleBaseChange_chartCanonical f F G φ
  have hpb := Stack.projectiveBundleMap_ofIso_isPullback f F G φ.symm
  have he : e = hpb.isoPullback := by
    refine hu.unique ⟨hπ, hc⟩ ⟨hpb.isoPullback_hom_snd, ?_⟩
    intro U V hVU
    obtain ⟨m, hm, hs, h⟩ := Scheme.Modules.projectiveBundleMap_chart f F G φ.inv U V hVU
    refine ⟨m, ?_, hs, ?_⟩
    · intro s
      rw [hm, Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    · exact (congrArg (colimit.ι (projectiveBundleGluingData G).functor V ≫ ·)
        hpb.isoPullback_hom_fst).trans h
  exact (congrArg (fun z => z.hom ≫ pullback.fst F.projectiveBundleπ f) he).trans
    hpb.isoPullback_hom_fst

end HodgeAtoms
