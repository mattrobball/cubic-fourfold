module

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import all HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

theorem fixedModuleDescentIso_def
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (M : DifferentialStackModules X)
    (δ : (dmModulePullback p hX hTX).obj M ≅ (dmModulePullback a hX hTX).obj M) :
    fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M δ =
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
      (square before).app M ≪≫ (dmModulePullback h hTX hTF).mapIso δ ≪≫ ((square after).app M).symm :=
  by rfl

end HodgeAtoms
