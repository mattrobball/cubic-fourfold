module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_at_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_at_section

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory


/-- At a section `σ` and its image `τ`, the tautological lines agree inside `F`. -/
theorem sameBase_line_at_point {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (F' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
    (iF : F'.carrier ⟶ F.carrier)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (T : Scheme.{u}) (ξ : Y.X.toSchPseudofunctor.obj ⟨op T⟩)
    (σ : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).obj (op ⟨T, ξ⟩))
    (τ : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj (op ⟨T, ξ⟩))
    (hτ : τ.1 = σ.1 ≫ stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi ⟨T, ξ⟩) :
    ∃ e : tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) ⟨T, ⟨ξ, ⟨⟨τ⟩⟩⟩⟩ ≅
        tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF') ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩,
      e.hom.hom ≫ tautologicalInclAtPoint Y hY F' hF' ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩ ≫
        (stackFiniteLocallyFree_pullbackHom iF ⟨T, ξ⟩).hom =
      tautologicalInclAtPoint Y hY F hF ⟨T, ⟨ξ, ⟨⟨τ⟩⟩⟩⟩ := by
  obtain ⟨e, he⟩ := sameBase_line_at_section Y hY F hF F' hF' iF hEpi ⟨T, ξ⟩ σ.1 σ.2 τ.1 τ.2 hτ
  refine ⟨e, ?_⟩
  have h1 := tautologicalInclAtPoint_eq Y hY F' hF' ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩
  have h2 := tautologicalInclAtPoint_eq Y hY F hF ⟨T, ⟨ξ, ⟨⟨τ⟩⟩⟩⟩
  exact (congrArg (e.hom.hom ≫ ·) ((congrArg (· ≫ (stackFiniteLocallyFree_pullbackHom iF ⟨T, ξ⟩).hom) h1).trans
    (Category.assoc _ _ _))).trans (he.trans h2.symm)

end HodgeAtoms.Stack
