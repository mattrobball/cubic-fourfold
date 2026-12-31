module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_at_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_pointwise

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The line comparison at a section, with the test modules replaced by isomorphic ones. -/
theorem exists_line_iso_at_section_comp {T : Scheme.{u}} (E E' G G' : FiniteLocallyFreeSheaf T)
    (c : E ≅ G) (c' : E' ≅ G') (b : G' ⟶ G)
    (θ : E' ⟶ E) (hθ : θ = c'.hom ≫ b ≫ c.inv)
    (hE : Epi ((Scheme.Modules.pullbackId T).hom.app (dualQuasicoherent E).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom))
    (s' : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T.Modules))
    (hs : s' ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E').obj : T.Modules) = 𝟙 T)
    (s : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (hs2 : s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules) = 𝟙 T)
    (hss : s = s' ≫ @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) (dualQuasicoherent E).obj
      (dualQuasicoherent E').obj (dualQuasicoherent E).property (dualQuasicoherent E').property _ hE) :
    ∃ e : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) ≅
        (FiniteLocallyFreeSheaf.pullback s').obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E'))),
      e.hom.hom ≫ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s' _) ≫
          (Scheme.Modules.pullback s').map (schemeTautologicalIncl E') ≫
          (Scheme.Modules.pullbackComp s' _).hom.app E'.obj ≫
          (Scheme.Modules.pullbackCongr hs).hom.app E'.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E'.obj ≫ c'.hom.hom) ≫ b.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s _) ≫
          (Scheme.Modules.pullback s).map (schemeTautologicalIncl E) ≫
          (Scheme.Modules.pullbackComp s _).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hs2).hom.app E.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj ≫ c.hom.hom := by
  obtain ⟨e, he⟩ := exists_line_iso_at_section E E' θ _ hE rfl s' hs s hs2 hss
  refine ⟨e, ?_⟩
  have h1 : θ.hom ≫ c.hom.hom = c'.hom.hom ≫ b.hom := by
    have h : θ ≫ c.hom = c'.hom ≫ b := by
      rw [hθ, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (·.hom) h
  have h2 := congrArg (· ≫ c.hom.hom) he
  simp only [Category.assoc] at h2 ⊢
  rw [← h1]
  exact h2

/-- The same comparison, written with the inclusion of the tautological line at a section. -/
theorem exists_line_iso_at_section_incl {T : Scheme.{u}} (E E' G G' : FiniteLocallyFreeSheaf T)
    (c : E ≅ G) (c' : E' ≅ G') (b : G' ⟶ G)
    (θ : E' ⟶ E) (hθ : θ = c'.hom ≫ b ≫ c.inv)
    (hE : Epi ((Scheme.Modules.pullbackId T).hom.app (dualQuasicoherent E).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom))
    (s' : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T.Modules))
    (hs : s' ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E').obj : T.Modules) = 𝟙 T)
    (s : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (hs2 : s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules) = 𝟙 T)
    (hss : s = s' ≫ @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) (dualQuasicoherent E).obj
      (dualQuasicoherent E').obj (dualQuasicoherent E).property (dualQuasicoherent E').property _ hE) :
    ∃ e : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent E))) ≅
      (FiniteLocallyFreeSheaf.pullback s').obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent E'))),
      e.hom.hom ≫ schemeTautologicalInclAtSection E' s' hs ≫ c'.hom.hom ≫ b.hom =
        schemeTautologicalInclAtSection E s hs2 ≫ c.hom.hom := by
  obtain ⟨e, he⟩ := exists_line_iso_at_section_comp E E' G G' c c' b θ hθ hE s' hs s hs2 hss
  exact ⟨e, (congrArg (e.hom.hom ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ b.hom) (schemeTautologicalInclAtSection_comp E' s' hs c'.hom.hom)))).trans
    (he.trans (schemeTautologicalInclAtSection_comp E s hs2 c.hom.hom).symm)⟩

/-- At a section over a test object `x`, the tautological lines agree inside `F`. -/
theorem sameBase_line_at_section {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (F' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
    (iF : F'.carrier ⟶ F.carrier)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (s' : x.base ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F')
      (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF') (projectiveBundlePoint x))).obj)
    (hs' : s' ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F')
      (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF') (projectiveBundlePoint x))).obj = 𝟙 x.base)
    (s : x.base ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))).obj = 𝟙 x.base)
    (hss : s = s' ≫ stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi x) :
    ∃ e : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))))) ≅
      (FiniteLocallyFreeSheaf.pullback s').obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F')
      (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF') (projectiveBundlePoint x))))),
      e.hom.hom ≫ schemeTautologicalInclAtSection (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F')
      (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF') (projectiveBundlePoint x)) s' hs' ≫
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F' hF' x).hom.hom ≫ (stackFiniteLocallyFree_pullbackHom iF x).hom =
        schemeTautologicalInclAtSection (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x)) s hs ≫
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).hom.hom := by
  obtain ⟨hE, hmap⟩ := stackProjTestSameBaseMap_apply Y hY F hF F' hF' iF hEpi x
  exact exists_line_iso_at_section_incl (T := x.base) _ _ _ _
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x)
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F' hF' x)
    (stackFiniteLocallyFree_pullbackHom iF x) _
    (stackProjTestSameBaseTheta_apply Y hY F hF F' hF' iF x) hE
    s' hs' s hs (hss.trans (congrArg (s' ≫ ·) hmap))

/-- At a section over a test object `x`, the tautological lines agree inside the pullback of `F`. -/
theorem baseChange_line_at_section {S : Scheme.{u}}
    (Y' Y : StackOver S) (hY' : IsDeligneMumford Y'.X) (hY : IsDeligneMumford Y.X)
    (v : StackOver.Hom Y' Y)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (E' : StackFiniteLocallyFreeModule Y'.X) {r' : ℕ}
    (hE' : ∀ (y : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : y.base), (E'.pullback y).rank t = r')
    (φ : E'.carrier ⟶ (stackFiniteLocallyFree_pullback v.left F).carrier)
    (hEpi : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom φ y).op).hom)
    (x : Y'.X.toSchPseudofunctor.CoGrothendieck)
    (s' : x.base ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent (projectiveBundleTestModule hY' (stackFiniteLocallyFree_toEtale E')
      (stackFiniteLocallyFree_toEtale_hasRank hY' E' r' hE') (projectiveBundlePoint x))).obj)
    (hs' : s' ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent (projectiveBundleTestModule hY' (stackFiniteLocallyFree_toEtale E')
      (stackFiniteLocallyFree_toEtale_hasRank hY' E' r' hE') (projectiveBundlePoint x))).obj = 𝟙 x.base)
    (s : x.base ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map v.left).obj x)))).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map v.left).obj x)))).obj = 𝟙 x.base)
    (hss : s = s' ≫ stackProjTestBundleMapOfDualEpi Y' Y hY' hY v F hF E' hE' φ hEpi x) :
    ∃ e : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map v.left).obj x)))))) ≅
      (FiniteLocallyFreeSheaf.pullback s').obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY' (stackFiniteLocallyFree_toEtale E')
      (stackFiniteLocallyFree_toEtale_hasRank hY' E' r' hE') (projectiveBundlePoint x))))),
      e.hom.hom ≫ schemeTautologicalInclAtSection (projectiveBundleTestModule hY' (stackFiniteLocallyFree_toEtale E')
      (stackFiniteLocallyFree_toEtale_hasRank hY' E' r' hE') (projectiveBundlePoint x)) s' hs' ≫
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY' E' hE' x).hom.hom ≫ (stackFiniteLocallyFree_pullbackHom φ x).hom =
        schemeTautologicalInclAtSection (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map v.left).obj x))) s hs ≫
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map v.left).obj x)).hom.hom := by
  obtain ⟨hE, hmap⟩ := stackProjTestBundleMapOfDualEpi_apply Y' Y hY' hY v F hF E' hE' φ hEpi x
  exact exists_line_iso_at_section_incl (T := x.base) _ _ _ _
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF ((Pseudofunctor.CoGrothendieck.map v.left).obj x))
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY' E' hE' x)
    (stackFiniteLocallyFree_pullbackHom φ x) _
    (stackProjTestMapOfCarrier_apply Y' Y hY' hY v F hF E' hE' φ x) hE
    s' hs' s hs (hss.trans (congrArg (s' ≫ ·) hmap))

end HodgeAtoms.Stack
