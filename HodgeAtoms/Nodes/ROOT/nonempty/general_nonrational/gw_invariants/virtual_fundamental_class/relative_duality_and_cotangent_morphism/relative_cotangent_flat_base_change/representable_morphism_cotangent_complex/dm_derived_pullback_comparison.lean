module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The comparison of derived pullback along a composite with successive pullbacks. -/
def dmDerivedPullbackCompIso
    {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))] :
    dmStackDerivedPullback (g.vcomp f) hX hZ ≅
      dmStackDerivedPullback f hX hY ⋙ dmStackDerivedPullback g hY hZ := by
  let F := inducedEtaleRingedToposMorphism f hX hY
  let G := inducedEtaleRingedToposMorphism g hY hZ
  let GF := inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ
  let FG := RingedToposMorphism.comp F G
  have hF := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing X) (S := EtaleRing Y) F
  have hG := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing Y) (S := EtaleRing Z) G
  have hFG := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing X) (S := EtaleRing Z) FG
  have hGF := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing X) (S := EtaleRing Z) GF
  letI := hF.choose
  letI := hG.choose
  letI := hFG.choose
  letI := hGF.choose
  letI := hF.choose_spec
  letI := hG.choose_spec
  letI := hFG.choose_spec
  letI := hGF.choose_spec
  let e := etaleRingedToposCompositionIso f g hX hY hZ
  exact totalPullbackTwoMorphismComparison.{u + 1} e ≪≫
    totalPullbackCompositionComparison.{u + 1} F G



end HodgeAtoms.Stack
