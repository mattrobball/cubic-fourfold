module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.monomial_faces
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_split
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cohomology_split.api
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false

/-- Apply the constant coefficient splitting on the module action groupoid. -/
theorem actionCohomologySplit
    (T : Grp (Over (Spec (.of ℂ)))) (hs : IsSplitTorusOver T)
    {X : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom X (schemeStack (Spec (.of ℂ)))}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := T.X) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := T.X) toBase))
    (Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hq : Y.IsQuasicoherent) (Z : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) (h : Y ⟶ Z) :
    let p := groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩
    let b := Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker
    let Q := dmModulePullback a.faceDrop hG hT
    let M := dmModulePullback a.mulWhisker hG hT
    let B := dmModulePullback b hG hT
    let m := (dmModulePullbackSquare hT hG hG hX a.mulWhisker p a.faceDrop p
      (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm
    let w := (dmModulePullbackSquare hT hG hG hX b p a.faceDrop a.smul
      (equivariantLinearization_hbq (Spec (.of ℂ)) T.X a)).symm
    let z := dmModulePullbackSquare hT hG hG hX a.mulWhisker a.smul b a.smul a.mul_smul
    let P := dmModulePullback p hX hG
    let A := dmModulePullback a.smul hX hG
    ∀ (y : P.obj Y ≅ A.obj Y) (x : P.obj Z ≅ A.obj Z),
    (M.map y.inv ≫ m.inv.app Y =
      z.hom.app Y ≫ B.map y.inv ≫ w.inv.app Y ≫ Q.map y.inv) →
    IsCoinductionEvaluation (P := P) (A := A) (Q := Q) (M := M) (B := B) m w z y x h →
    P.map h ≫ x.hom = y.hom ≫ A.map h ∧
      ∃ r : Z ⟶ Y, h ≫ r = 𝟙 _ ∧ P.map (r ≫ h) ≫ x.hom = x.hom ≫ A.map (r ≫ h) := by
  refine fun y x hy he => ?_
  let p := groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩
  have hp : (dmModulePullback p hX hG).Additive := dmModulePullback_additive p hX hG
  have ha : (dmModulePullback a.smul hX hG).Additive := dmModulePullback_additive a.smul hX hG
  have hb := actionMonomialCoproduct T hs hX a hG hT Y y hq
  exact IsCoinductionEvaluation.split
    (dmModulePullbackAdj p hX hG) (dmModulePullbackAdj a.faceDrop hG hT)
    (dmModulePullback a.smul hX hG) (dmModulePullback a.mulWhisker hG hT)
    (dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hG hT)
    (dmModulePullbackSquare hT hG hG hX a.mulWhisker p a.faceDrop p
      (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm
    (dmModulePullbackSquare hT hG hG hX (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker)
      p a.faceDrop a.smul (equivariantLinearization_hbq (Spec (.of ℂ)) T.X a)).symm
    (dmModulePullbackSquare hT hG hG hX a.mulWhisker a.smul
      (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) a.smul a.mul_smul)
    x y (dmModulePullbackAdj a.smul hX hG).isLeftAdjoint hb hy h he

end HodgeAtoms
