module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_of_chart_restrictions
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_etale_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale.api
import HodgeAtoms.Nodes.change.finite_locally_free_transition_id_of_comp
import StacksFrontier.Algebra.Homology.ShortComplex.ShortExactTransport

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Cartesian lift of the étale quotient by a nowhere-vanishing section: given a sheaf `G`
on the small étale site with maps `𝒪_Y → F → G` short exact, whose Zariski restriction to
every étale chart `U → Y` is a finite locally free cokernel of constant rank `r - 1` on `U`,
there is a Cartesian finite locally free module `Q` of constant rank `r - 1` whose small
étale restriction fits in the corresponding short exact sequence
`𝒪_Y → F → Q` on the small étale site. -/
@[blueprint "chern_vanishing_section_cartesian_lift"]
theorem chernVanishingSectionCartesianLift
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hlf : (stackFiniteLocallyFree_toEtale F).IsLocallyFree)
    (ξ : (stackFiniteLocallyFree_toEtale F).sections)
    (hξ : IsNowhereVanishing ⟨Y, hY⟩ ⟨stackFiniteLocallyFree_toEtale F, hlf⟩ ξ)
    (hr : 1 ≤ r)
    (G : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    (f : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y.X) ⟶
      stackFiniteLocallyFree_toEtale F)
    (g : stackFiniteLocallyFree_toEtale F ⟶ G)
    (w : f ≫ g = 0)
    (_hw : (ShortComplex.mk f g w).ShortExact)
    (hchart : ∀ (U : Scheme.{u})
        (u : (schemeStack U).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor)
        (hu : IsRepresentableWith (HoldsViaSome @Etale) u),
        ∃ (GU : FiniteLocallyFreeSheaf U),
          (∀ p : U, GU.rank p = r - 1) ∧
          Nonempty (Stacks.SheafOfModules.uliftFunctor.{u, u, u, u, u + 1}.obj GU.obj ≅
            (zariskiRestriction Y.X.toSchPseudofunctor U u hu).obj G) ∧
          ∃ (wU : (zariskiRestriction Y.X.toSchPseudofunctor U u hu).map f ≫
              (zariskiRestriction Y.X.toSchPseudofunctor U u hu).map g = 0),
            (ShortComplex.mk
              ((zariskiRestriction Y.X.toSchPseudofunctor U u hu).map f)
              ((zariskiRestriction Y.X.toSchPseudofunctor U u hu).map g) wU).ShortExact ∧
            Nonempty (IsColimit (CokernelCofork.ofπ
              ((zariskiRestriction Y.X.toSchPseudofunctor U u hu).map g) wU))) :
    ∃ (Q : StackFiniteLocallyFreeModule Y.X)
      (hQ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (Q.pullback x).rank t = r - 1)
      (f' : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y.X) ⟶
        stackFiniteLocallyFree_toEtale F)
      (g' : stackFiniteLocallyFree_toEtale F ⟶ stackFiniteLocallyFree_toEtale Q)
      (w' : f' ≫ g' = 0),
      (ShortComplex.mk f' g' w').ShortExact := by
  let qcoh := SheafOfModules.isQuasicoherent (structureSheaf Y.X.toSchPseudofunctor)
  have hFq : qcoh (stackFiniteLocallyFree_toEtale F) := by
    obtain ⟨q, hq⟩ := hlf.exists_isLocallyFreeData
    letI : q.IsLocallyFreeData := hq
    exact (q.quasiCoherentData).isQuasicoherent
  have hUnitRank : EtaleModuleHasRank
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y.X)) 1 :=
    stackFiniteLocallyFree_toEtale_hasRank hY.1 (stackFiniteLocallyFree_unit Y.X) 1
      (stackFiniteLocallyFree_unit_rank Y.X)
  have hUnitQ : qcoh (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y.X)) := by
    obtain ⟨q, hq, _⟩ := hUnitRank.exists_frames
    letI : q.IsLocallyFreeData := hq
    exact (q.quasiCoherentData).isQuasicoherent
  obtain ⟨_, hCoker, _⟩ := qcoherentModules_weakSerre Y.X hY.1
  letI : qcoh.IsClosedUnderCokernels := hCoker
  let hEc : qcoh (cokernel f) := qcoh.prop_cokernel f hUnitQ hFq
  have hGqc : qcoh G := by
    have hc : IsColimit (CokernelCofork.ofπ g w) := _hw.gIsCokernel
    have hstd : IsColimit (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)) :=
      cokernelIsCokernel f
    exact qcoh.prop_of_iso (hstd.coconePointUniqueUpToIso hc) hEc
  have hrG : EtaleModuleHasRank G (r - 1) :=
    etaleModuleHasRank_of_chartRestrictions hY.1 G (r - 1) hGqc fun U u hu => by
      obtain ⟨GU, hGU, hiso, -⟩ := hchart U u hu
      exact ⟨GU, hGU, hiso⟩
  let obj := fun x : Y.X.toSchPseudofunctor.CoGrothendieck =>
    projectiveBundleTestModule hY.1 G hrG (projectiveBundlePoint x)
  let tr : ∀ {x' x : Y.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      (FiniteLocallyFreeSheaf.pullback a.base).obj (obj x) ≅ obj x' :=
    fun {_ _} a => stackProjNativeComparison Y.X hY.1 G hrG a
  have hi : ∀ x, tr (𝟙 x) = (FiniteLocallyFreeSheaf.pullbackId x.base).app (obj x) := by
    intro x
    apply finiteLocallyFree_transition_id_of_comp
    have htr : ∀ (a b : x ⟶ x), a = b → HEq (tr a).hom (tr b).hom := by
      rintro a _ rfl
      rfl
    have he : (tr (𝟙 x)).hom = (tr (𝟙 x ≫ 𝟙 x)).hom :=
      eq_of_heq (htr _ _ (Category.id_comp (𝟙 x)).symm)
    exact he.trans (stackProjNativeComparison_comp_hom hY.1 G hrG (𝟙 x) (𝟙 x))
  have hc : ∀ {x'' x' x : Y.X.toSchPseudofunctor.CoGrothendieck}
      (a : x'' ⟶ x') (b : x' ⟶ x), tr (a ≫ b) =
        ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app (obj x) ≪≫
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (tr b)) ≪≫ tr a := by
    intro x'' x' x a b
    apply Iso.ext
    simp only [Iso.trans_hom, Category.assoc]
    exact stackProjNativeComparison_comp_hom hY.1 G hrG a b
  let Q := stackFiniteLocallyFree_ofTrans (Z := Y.X) obj tr hi hc
  have hQ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (Q.pullback x).rank t = r - 1 := by
    intro x t
    change (obj x).rank t = r - 1
    exact (FiniteLocallyFreeSheaf.isConstantRank_iff (obj x) (r - 1)).mp
      (projectiveBundleTestModule_isConstantRank hY.1 G hrG (projectiveBundlePoint x)) t
  obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_of_localIso Q G
    (nativeTestModule_etaleSections hY.1 G hrG hi hc)
  obtain ⟨w', hw'⟩ := Stacks.ShortComplex.shortExact_comp_iso f g w _hw e.symm
  exact ⟨Q, hQ, f, g ≫ e.symm.hom, w', hw'⟩

end HodgeAtoms.Stack
