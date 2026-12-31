module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_g_eq_classifying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_section_formula
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open ProjectiveBundles.projectiveBundle

namespace HodgeAtoms

/-- Pulling back the tautological sections along the map of a line quotient
recovers the sections given by its adjoint. -/
@[blueprint "sections_map_pulls_O1"]
theorem sectionsMapPullsO1 {X Y : Scheme.{u}} (c : X ⟶ Y)
    (F : Y.Modules) [F.IsQuasicoherent] (L : InvertibleSheaf X)
    [IsIso L.obj.projectiveBundleπ]
    (β : F ≅ (Scheme.Modules.pushforward c).obj L.obj) :
    let ψ := (Scheme.Modules.pullback c).map β.hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction c).counit.app L.obj
    ∀ [Epi ψ],
    let g := inv L.obj.projectiveBundleπ ≫
      Scheme.Modules.projectiveBundleMap c F L.obj ψ ≫
      (Stack.projectiveBundleIsoRelativeProj ⟨F, inferInstance⟩).hom
    let T := (twistingSheaf Y F 1).obj
    ∃ δ : (Scheme.Modules.pullback g).obj T ≅ L.obj,
      ∀ v : Γ(L.obj, ⊤), δ.hom.app ⊤
        (g.pullbackSectionsLE T ⊤ ⊤ (by simp)
          ((universalQuotient Y F).app ⊤
            ((projection Y F).pullbackSectionsLE F ⊤ ⊤ (by simp) (β.inv.app ⊤ v)))) = v :=
  fun {_hEpi} => by
  let ψ : (Scheme.Modules.pullback c).obj F ⟶ L.obj :=
    (Scheme.Modules.pullback c).map β.hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction c).counit.app L.obj
  let g : X ⟶ ProjectiveBundles.projectiveBundle Y F :=
    inv L.obj.projectiveBundleπ ≫
      Scheme.Modules.projectiveBundleMap c F L.obj ψ ≫
      (Stack.projectiveBundleIsoRelativeProj ⟨F, inferInstance⟩).hom
  let Tmod : (ProjectiveBundles.projectiveBundle Y F).Modules :=
    (twistingSheaf Y F 1).obj
  let Fq : QuasicoherentSheaf Y := ⟨F, inferInstance⟩
  have hpb : ((QuasicoherentSheaf.pullback c).obj Fq).obj = (Scheme.Modules.pullback c).obj F :=
    QuasicoherentSheaf.pullback_obj_obj c Fq
  let ψQ : ((QuasicoherentSheaf.pullback c).obj Fq).obj ⟶ L.obj := (eqToIso hpb).hom ≫ ψ
  have hEpiψQ : Epi ψQ :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom (eqToIso hpb))) _hEpi
  let gQ : X ⟶ ProjectiveBundles.projectiveBundle Y F :=
    @classifyingMap Y X c Fq L ψQ hEpiψQ
  have hg : g = gQ := sectionsMapPullsO1_g_eq_classifying c F L ψ
  change ∃ δ : (Scheme.Modules.pullback g).obj ((twistingSheaf Y F 1).obj) ≅ L.obj,
    ∀ v : Γ(L.obj, ⊤), δ.hom.app ⊤
      (g.pullbackSectionsLE ((twistingSheaf Y F 1).obj) ⊤ ⊤ (by simp)
        ((universalQuotient Y F).app ⊤
          ((projection Y F).pullbackSectionsLE F ⊤ ⊤ (by simp) (β.inv.app ⊤ v)))) = v
  rw [hg]
  exact sectionsMapPullsO1_section_formula c F L β

end HodgeAtoms
