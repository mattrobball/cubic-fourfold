module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_alg
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_square_app
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_faces
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
set_option cleanup.letToHave false
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] dmModulePullback_additive
local notation "ccShape" => ComplexShape.up ℤ
variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)


/-- Express the module cocycle via the three face squares. -/
theorem moduleInverseFaceEquation
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).obj M ≅
        (dmModulePullback a.smul hX hG).obj M)
    (hc : twoTermCocycleLaw S G hX a hG hT l) :
    (dmModulePullback a.mulWhisker hG hT).map l.inv ≫
        (dmModulePullbackSquare hT hG hG hX a.mulWhisker (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.faceDrop (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).hom.app M =
      (dmModulePullbackSquare hT hG hG hX a.mulWhisker a.smul (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) a.smul a.mul_smul).hom.app M ≫
        (dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hG hT).map l.inv ≫
        (dmModulePullbackSquare hT hG hG hX (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.faceDrop a.smul (equivariantLinearization_hbq S G a)).hom.app M ≫
        (dmModulePullback a.faceDrop hG hT).map l.inv := by
  refine moduleFaceOfExpanded hX hG hT
    (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.smul a.faceDrop a.mulWhisker
    (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker)
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) (equivariantLinearization_hbq S G a)
    a.mul_smul M l ?_
  exact twoTermCocycleLaw_pullbackHom hX a hG hT l rfl rfl rfl rfl rfl
    (equivariantLinearization_hbq S G a) HEq.rfl hc

end HodgeAtoms
