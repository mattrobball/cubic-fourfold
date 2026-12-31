module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_presheaf_sheafification_has_rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_global_sections_pointwise_frame
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

/-- If a Cartesian finite locally free module `F` on a Deligne–Mumford stack `Y` has constant
rank `ρ`, then its small étale restriction has constant rank `ρ` in the sense of
`EtaleModuleHasRank`. -/
theorem stackFiniteLocallyFree_toEtale_hasRank (hY : IsDeligneMumford Y)
    (F : StackFiniteLocallyFreeModule Y) (ρ : ℕ)
    (hF : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ) :
    EtaleModuleHasRank (stackFiniteLocallyFree_toEtale F) ρ := by
  obtain ⟨I, X, hX, hs⟩ := stackFiniteLocallyFree_exists_etaleLocalFrame hY F ρ hF
  refine etalePresheafSheafification_hasRank (stackFiniteLocallyFree_etalePresheaf F.carrier) ρ
    ⟨I, X, hX, fun i => ?_⟩
  obtain ⟨s, hs⟩ := hs i
  refine ⟨s, fun V f => ?_⟩
  exact etaleGlobalSections_combination_bijective F V
    (fun k => etaleGlobalSectionsRestrict F.carrier f (s k))
    (fun j => hs ((NatTrans.mapElements f.φ.hom).obj j) _ (etaleSiteHomToCoGroth f j))

end EtaleRestriction

end HodgeAtoms.Stack
