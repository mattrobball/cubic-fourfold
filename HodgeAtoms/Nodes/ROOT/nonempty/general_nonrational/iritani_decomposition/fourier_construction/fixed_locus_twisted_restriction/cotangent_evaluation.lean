module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- Along an equivalence over a fixed base scheme, pulling back the relative
differentials of the target along the equivalence identifies them with the
relative differentials of the source, compatibly on sections. -/
theorem bigJFixed_cotangent_evaluation {S : Scheme.{0}} {X Y : StackOver S}
    (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)
    (e : StackOver.Hom X Y) (he : e.left.IsFiberwiseEquiv) :
    ∃ d : (dmModulePullback e.left hY hX).obj (dmBaseDifferentials hY Y.toBase) ≅
      dmBaseDifferentials hX X.toBase,
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hY
        (schemeStack_isDeligneMumford S) hX Y.toBase X.toBase e.left d.hom := by
  let cell : @Iso (X.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((Over.Hom.left e).vcomp Y.toBase)
      (X.toBase.vcomp
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)) :=
    eqToIso (Over.w e) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor X.toBase).symm
  have cart : IsTwoCartesian e.left X.toBase Y.toBase
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) :=
    Stack.isTwoCartesian_of_isFiberwiseEquiv he
      (StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack S)) cell.hom.as
      (fun U => ⟨cell.inv.as.app U,
        congrArg (fun x => x.as.app U) cell.hom_inv_id,
        congrArg (fun x => x.as.app U) cell.inv_hom_id⟩)
  exact (dmRelativeDifferentialBaseChange
    (X := schemeStack S) (Y := Y.X) (X' := schemeStack S) (Y' := X.X)
    (schemeStack_isDeligneMumford S) hY
    (schemeStack_isDeligneMumford S) hX Y.toBase X.toBase
    (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) e.left
    cart).exists

end HodgeAtoms
