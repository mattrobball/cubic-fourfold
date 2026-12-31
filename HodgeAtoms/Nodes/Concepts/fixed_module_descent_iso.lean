module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Restrict an isomorphism between the projection and action pullbacks of a module sheaf
along a map of action groupoids, using the two given cells to change the order of pullback.
Each square comparison is the module-pullback composition isomorphism, then the
2-morphism comparison `Sheaf.modulePullbackTwoIso` applied to the ringed étale topos
2-cell isomorphism `etaleRingedToposTwoCellIso` induced by the given cell, then the
inverse composition isomorphism. -/
@[blueprint "fixed_module_descent_iso"]
def fixedModuleDescentIso
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (M : DifferentialStackModules X)
    (δ : (dmModulePullback p hX hTX).obj M ≅ (dmModulePullback a hX hTX).obj M) :
    (dmModulePullback p' hF hTF).obj ((dmModulePullback i hX hF).obj M) ≅
      (dmModulePullback a' hF hTF).obj ((dmModulePullback i hX hF).obj M) :=
  let square {q : StackInGroupoids.Hom TX X} {q' : StackInGroupoids.Hom TF F}
      (c : (q' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ q) :
      dmModulePullback i hX hF ⋙ dmModulePullback q' hF hTF ≅
        dmModulePullback q hX hTX ⋙ dmModulePullback h hTX hTF :=
    let cellComparison :
        dmModulePullback (Pseudofunctor.StrongTrans.vcomp q' i) hX hTF ≅
          dmModulePullback (Pseudofunctor.StrongTrans.vcomp h q) hX hTF := by
      unfold dmModulePullback
      exact Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hTF c)
    dmModulePullbackComp q' i hTF hF hX ≪≫ cellComparison ≪≫
      (dmModulePullbackComp h q hTF hTX hX).symm
  (square before).app M ≪≫ (dmModulePullback h hTX hTF).mapIso δ ≪≫ ((square after).app M).symm

end HodgeAtoms
