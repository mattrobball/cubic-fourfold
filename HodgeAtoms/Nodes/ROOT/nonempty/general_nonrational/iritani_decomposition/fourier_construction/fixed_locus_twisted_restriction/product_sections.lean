module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_resolution_cutoff
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etale_affine_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import StacksFrontier.CategoryTheory.Sites.Modules.Localization.Differentials
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

/-- On a quasi-coherent module on an affine scheme's small étale site,
endomorphisms are equivalent to endomorphisms on the terminal chart. -/
theorem bigJFixed_product_sections {V : Scheme.{0}} [IsAffine V]
    (M : SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor))) (hm : M.IsQuasicoherent) :
    Function.Bijective (fun f : M ⟶ M => f.val.app (op (schemeEtaleObj V (𝟙 V)))) := by
  let X := (schemeStack V).toSchPseudofunctor
  let T := op (schemeEtaleObj V (𝟙 V))
  let e := structureSheafComparison_gen X
  let F := SheafOfModules.restrictScalars.{1} e.inv
  let FF : F.FullyFaithful := Stacks.SheafOfModules.fullyFaithfulRestrictScalarsOfIsIso e.inv
  let K := F.obj M
  have hK : K.IsQuasicoherent := isQuasicoherent_restrictScalars_of_iso e.symm hm
  have h := affineEtaleTerminal_evaluation_bijective V ‹_› K K hK
  constructor
  · intro f g hfg
    apply FF.map_injective
    apply h.1
    ext x
    exact ConcreteCategory.congr_hom hfg x
  · intro f
    let u : K.val.obj T ⟶ K.val.obj T := (ModuleCat.restrictScalars (e.inv.hom.app T).hom).map f
    obtain ⟨g,hg⟩ := h.2 u
    refine ⟨FF.preimage g, ?_⟩
    rw [← FF.map_preimage g] at hg
    ext x
    exact ConcreteCategory.congr_hom hg x
end HodgeAtoms.Stack
