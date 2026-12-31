module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_aug
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms
universe u
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- The two relative differential comparisons for a group action are the
base changes along the projection and the action, respectively. -/
theorem bigJFixed_action_differentials {S : Scheme.{u}} {G : Over S} [GrpObj G]
    (X : StackOver S) (act : DmStackGroupAction (S := S) (G := G) X.X X.toBase)
    (hX : IsDeligneMumford X.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X) :
    let Y : StackOver G.left := ⟨(groupSchemeActionProduct G X).X, actFst (G := G) X.toBase⟩
    let Ω := dmBaseDifferentials hX X.toBase
    let Ω' := dmBaseDifferentials hGX Y.toBase
    let p : StackInGroupoids.Hom Y.X X.X := groupSchemeActionProjectionPseudofunctor G X
    ∃ (d : (dmModulePullback p hX hGX).obj Ω ≅ Ω')
      (e : (dmModulePullback act.smul hX hGX).obj Ω ≅ Ω'),
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
        (schemeStack_isDeligneMumford G.left) hGX X.toBase Y.toBase p d.hom ∧
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
        (schemeStack_isDeligneMumford G.left) hGX X.toBase Y.toBase act.smul e.hom := by
  intro Y Ω Ω' p
  have hp := (dmRelativeDifferentialBaseChange
    (X := schemeStack S) (Y := X.X) (X' := schemeStack G.left) (Y' := (groupSchemeActionProduct G X).X)
    (schemeStack_isDeligneMumford S) hX
    (schemeStack_isDeligneMumford G.left) hGX X.toBase Y.toBase (groupToBase (G := G)) p
    (isTwoCartesian_groupSchemeActionProjection (X := X.X) (G := G) (toBaseX := X.toBase))).exists
  have ha := (dmRelativeDifferentialBaseChange
    (X := schemeStack S) (Y := X.X) (X' := schemeStack G.left) (Y' := (groupSchemeActionProduct G X).X)
    (schemeStack_isDeligneMumford S) hX
    (schemeStack_isDeligneMumford G.left) hGX X.toBase Y.toBase (groupToBase (G := G)) act.smul
    (isTwoCartesian_groupSchemeAction (X := X.X) (toBaseX := X.toBase) (G := G) act)).exists
  exact hp.elim fun d hd => ha.elim fun e he => ⟨d, e, hd, he⟩

end HodgeAtoms
