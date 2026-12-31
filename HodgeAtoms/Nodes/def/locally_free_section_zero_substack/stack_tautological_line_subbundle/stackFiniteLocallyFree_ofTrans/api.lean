module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_etale_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.change.finite_locally_free_transition_id_of_comp

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Realize a small étale line bundle by a rank-one Cartesian module. -/
@[blueprint "stack_finite_locally_free_of_etale_rank_one"]
theorem stackFiniteLocallyFree_ofEtale_rank_one
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.toSchPseudofunctor) L] :
    ∃ E : StackFiniteLocallyFreeModule Y,
      (∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = 1) ∧
      Nonempty (stackFiniteLocallyFree_toEtale E ≅ L) := by
  have hr : EtaleModuleHasRank L 1 := by
    obtain ⟨q, hq⟩ := hL.exists_isInvertible
    refine EtaleModuleHasRank.intro q hq.isLocallyFreeData ?_
    intro i
    let := hq.basisSubsingleton i
    obtain ⟨a⟩ := hq.basisNonempty i
    exact ⟨{ toFun := fun _ => 0
             invFun := fun _ => a
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _ }⟩
  let obj := fun x : Y.toSchPseudofunctor.CoGrothendieck =>
    projectiveBundleTestModule hY L hr (projectiveBundlePoint x)
  let tr : ∀ {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      (FiniteLocallyFreeSheaf.pullback a.base).obj (obj x) ≅ obj x' :=
    fun {_ _} a => stackProjNativeComparison Y hY L hr a
  have hi : ∀ x, tr (𝟙 x) = (FiniteLocallyFreeSheaf.pullbackId x.base).app (obj x) := by
    intro x
    apply finiteLocallyFree_transition_id_of_comp
    have htr : ∀ (a b : x ⟶ x), a = b → HEq (tr a).hom (tr b).hom := by
      rintro a _ rfl
      rfl
    have he : (tr (𝟙 x)).hom = (tr (𝟙 x ≫ 𝟙 x)).hom :=
      eq_of_heq (htr _ _ (Category.id_comp (𝟙 x)).symm)
    exact he.trans (stackProjNativeComparison_comp_hom hY L hr (𝟙 x) (𝟙 x))
  have hc : ∀ {x'' x' x : Y.toSchPseudofunctor.CoGrothendieck}
      (a : x'' ⟶ x') (b : x' ⟶ x), tr (a ≫ b) =
        ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app (obj x) ≪≫
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (tr b)) ≪≫ tr a := by
    intro x'' x' x a b
    apply Iso.ext
    simp only [Iso.trans_hom, Category.assoc]
    exact stackProjNativeComparison_comp_hom hY L hr a b
  let E := stackFiniteLocallyFree_ofTrans (Z := Y) obj tr hi hc
  refine ⟨E, ?_, stackFiniteLocallyFree_toEtale_of_localIso E L
    (nativeTestModule_etaleSections hY L hr hi hc)⟩
  intro x t
  change (obj x).rank t = 1
  exact (FiniteLocallyFreeSheaf.isConstantRank_iff (obj x) 1).mp
    (projectiveBundleTestModule_isConstantRank hY L hr (projectiveBundlePoint x)) t

end HodgeAtoms.Stack
