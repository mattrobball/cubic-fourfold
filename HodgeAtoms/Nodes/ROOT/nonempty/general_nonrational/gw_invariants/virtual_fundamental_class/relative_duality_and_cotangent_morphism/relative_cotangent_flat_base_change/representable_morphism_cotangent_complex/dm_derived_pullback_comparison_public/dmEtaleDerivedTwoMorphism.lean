module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)


/-- The comparison induced by an invertible 2-cell on total derived pullback. -/
@[blueprint "HodgeAtoms.Stack.dmEtaleDerivedTwoMorphism"]
def dmEtaleDerivedTwoMorphism {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : StackInGroupoids.Hom Y X}
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := StackInGroupoids.toSchPseudofunctor Y)
      (G := StackInGroupoids.toSchPseudofunctor X)) f g)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))] :
    dmStackDerivedPullback f hX hY ≅ dmStackDerivedPullback g hX hY :=
  by
    let F := inducedEtaleRingedToposMorphism f hX hY
    let G := inducedEtaleRingedToposMorphism g hX hY
    have hF := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
      (R := EtaleRing X) (S := EtaleRing Y) F
    have hG := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
      (R := EtaleRing X) (S := EtaleRing Y) G
    letI := hF.choose
    letI := hG.choose
    letI := hF.choose_spec
    letI := hG.choose_spec
    exact totalPullbackTwoMorphismComparison.{u + 1}
      (etaleRingedToposTwoCellIso hX hY a)


end HodgeAtoms.Stack
