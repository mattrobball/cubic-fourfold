module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Module pullback along any morphism of Deligne–Mumford stacks keeps the constant rank of a
locally free module on the small étale site. -/
theorem etaleModuleHasRank_modulePullback
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (r : ℕ)
    (hRank : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj M) r) :
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj
        ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hY)).obj M)) r := by
  obtain ⟨q₀, hq₀, hr₀⟩ := hRank.exists_frames
  obtain ⟨q₁, hq₁, hr₁⟩ :=
    rankData_of_restrictScalars_cancel (structureSheafComparison X) M r q₀ hq₀ hr₀
  obtain ⟨f, -, -, hfin, hTrans⟩ :=
    StacksBridge.ringedToposModulePullback_finiteLocallyFreeData_of_isFiniteLocallyFreeOnSite
      (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY) M q₁ hq₁ r hr₁
  obtain ⟨q₂, hq₂, hr₂⟩ := hTrans
    (Stacks.AlgebraicGeometry.RingedToposHom.isFiniteLocallyFreeOnSite_pullbackModules f _ hfin)
  obtain ⟨q₃, hq₃, hr₃⟩ :=
    transport_rank_scalars (structureSheafComparison Y).symm _ r q₂ hq₂ hr₂
  exact EtaleModuleHasRank.intro q₃ hq₃ hr₃

end HodgeAtoms.Stack
