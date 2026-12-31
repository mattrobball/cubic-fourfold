module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)



/-- The unit comparison for small étale derived pullback. -/
def dmDerivedPullbackIdentityIso
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))] :
    dmStackDerivedPullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX ≅ 𝟭 _ := by
  let F := inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX
  let I := RingedToposMorphism.id (EtaleRing X)
  have hF := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing X) (S := EtaleRing X) F
  have hI := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing X) (S := EtaleRing X) I
  letI := hF.choose
  letI := hI.choose
  letI := hF.choose_spec
  letI := hI.choose_spec
  exact totalPullbackTwoMorphismComparison.{u + 1} (etaleRingedToposIdentityIso X hX) ≪≫
    totalPullbackIdentityComparison.{u + 1} (EtaleRing X)

end HodgeAtoms.Stack
