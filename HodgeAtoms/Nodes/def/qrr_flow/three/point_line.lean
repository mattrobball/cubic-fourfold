module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_twist_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_at_point
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclPullbackMono

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The inclusion at a section stays injective after any further base change. -/
theorem qrrFlowSectionMono {T : Scheme.{0}} (E : FiniteLocallyFreeSheaf T)
    (s : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj = 𝟙 T)
    {G : T.Modules} (g : E.obj ⟶ G) [IsIso g] {X : Scheme.{0}} (a : X ⟶ T) :
    Mono ((Scheme.Modules.pullback a).map (schemeTautologicalInclAtSection E s hs ≫ g)) := by
  let π := Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj
  have h : Mono ((Scheme.Modules.pullback a).map
      ((Scheme.Modules.pullback s).map (schemeTautologicalIncl E))) := by
    let e := Scheme.Modules.pullbackComp a s
    have h₁ := schemeTautologicalIncl_pullback_mono E (a ≫ s)
    have h₂ := e.hom.naturality (schemeTautologicalIncl E)
    rw [Functor.comp_map] at h₂
    have hm : Mono ((Scheme.Modules.pullback a).map ((Scheme.Modules.pullback s).map
        (schemeTautologicalIncl E)) ≫ e.hom.app _) := by
      rw [h₂]
      infer_instance
    exact mono_of_mono _ (e.hom.app _)
  have h₂ : IsIso ((Scheme.Modules.pullbackComp s π).hom.app E.obj) :=
    ((Scheme.Modules.pullbackComp s π).app E.obj).isIso_hom
  have h₃ : IsIso ((Scheme.Modules.pullbackCongr hs).hom.app E.obj) :=
    ((Scheme.Modules.pullbackCongr hs).app E.obj).isIso_hom
  have h₄ : IsIso ((Scheme.Modules.pullbackId T).hom.app E.obj) :=
    ((Scheme.Modules.pullbackId T).app E.obj).isIso_hom
  rw [schemeTautologicalInclAtSection_comp]
  simp only [Functor.map_comp]
  infer_instance

/-- At a test scheme the twisting bundle is the dual of a universally injective
line in the bundle at the projected test point. -/
theorem qrrFlowPointLine {S : Scheme.{0}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ x t, (F.pullback x).rank t = ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    let τ := stackTautologicalLineSubbundle Y hY F hF
    let π := stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
    ∃ (L : InvertibleSheaf y.base) (_ : (τ.twisting.pullback y).obj ≅ L.dual.obj)
      (i : L.obj ⟶ ((stackFiniteLocallyFree_pullback π.left F).pullback y).obj),
      ∀ {X : Scheme.{0}} (a : X ⟶ y.base), Mono ((Scheme.Modules.pullback a).map i) := by
  intro τ π
  erw [τ.twisting_pullback_eq, τ.line_eq, tautologicalLineModule_pullback Y hY F hF y,
    stackFiniteLocallyFree_pullback_proj_pullback Y hY F hF π.left rfl F y]
  let A := stackFiniteLocallyFree_toEtale F
  have hA := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
  let M := tautologicalLineObj Y hY A hA y
  have hr : ∀ t, M.rank t = 1 := by
    have h := τ.line_rank_eq y
    rw [τ.line_eq, tautologicalLineModule_pullback Y hY F hF y] at h
    exact h
  let L : InvertibleSheaf y.base :=
    ⟨M.obj, (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one M).mpr hr⟩
  refine ⟨L, eqToIso ((FiniteLocallyFreeSheaf.dual_obj M).trans (InvertibleSheaf.dual_obj L).symm), tautologicalInclAtPoint Y hY F hF y, ?_⟩
  intro X a
  let x := stackProjTestPoint Y hY A hA y
  let e := stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x
  have hi : IsIso e.hom.hom := ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso e).isIso_hom
  rw [tautologicalInclAtPoint_eq]
  exact qrrFlowSectionMono _ _ _ e.hom.hom a
end HodgeAtoms.Stack
