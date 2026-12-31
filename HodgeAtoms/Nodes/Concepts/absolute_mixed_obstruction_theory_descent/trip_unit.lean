module

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_point.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.triple_rigidity
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On the two units, all three action faces are the same unit section. -/
theorem mixedTripUnit
    {k : Type} [Field k] {M : StackOver (Spec (CommRingCat.of k))}
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (act : DmStackGroupAction (G := G) M.X M.toBase) :
    ∀
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : (tripDom (G := G) M.toBase).toSchPseudofunctor.obj V),
    let u := ((M.toBase.app V).toFunctor.obj y.snd).down.as ≫ (η[G]).left
    y.fst.fst.down.as = u → y.fst.snd.down.as = u →
    (act.mulWhisker.app V).toFunctor.obj y = (act.unitMap.app V).toFunctor.obj y.snd ∧
    ((act.assoc.vcomp act.actWhisker).app V).toFunctor.obj y = (act.unitMap.app V).toFunctor.obj y.snd ∧
    (act.faceDrop.app V).toFunctor.obj y = (act.unitMap.app V).toFunctor.obj y.snd := by
  intro V y u hf hg
  have ux := congrArg (fun x => ((x.app V).toFunctor.obj y.snd).down.as) act.unitMap_fst
  have ux' : ((act.unitMap.app V).toFunctor.obj y.snd).fst.down.as = u :=
    ux.trans (schemeStackMap_point_down_as _ V _)
  have us : ((act.unitMap.app V).toFunctor.obj y.snd).snd = y.snd :=
    congrArg (fun x => (x.app V).toFunctor.obj y.snd) act.unitMap_snd
  have recognize (z : (groupSchemeActionProduct G M).X.toSchPseudofunctor.obj V)
      (h : z.fst.down.as = u) (h' : z.snd = y.snd) :
      z = (act.unitMap.app V).toFunctor.obj y.snd := by
    have hfst : z.fst = ((act.unitMap.app V).toFunctor.obj y.snd).fst :=
      congrArg (fun a => ULift.up (Discrete.mk a)) (h.trans ux'.symm)
    have hsnd := h'.trans us.symm
    revert hfst hsnd
    generalize (act.unitMap.app V).toFunctor.obj y.snd = v
    obtain ⟨a,b,c⟩ := z
    obtain ⟨a',b',c'⟩ := v
    intro ha hb
    change a = a' at ha
    change b = b' at hb
    subst a' b'
    have hc : c = c' := Iso.ext (Discrete.hom_eq (X := ((schemeOverStack G).toBase.app V |>.toFunctor.obj a).down) (Y := ((M.toBase.app V).toFunctor.obj b).down))
    rw [hc]
  have r := recognize ((act.faceDrop.app V).toFunctor.obj y)
    ((congrArg (fun x => ((x.app V).toFunctor.obj y).down.as) act.faceDrop_fst).trans hg)
    (congrArg (fun x => (x.app V).toFunctor.obj y) act.faceDrop_snd)
  refine ⟨recognize _ ?_ ?_,recognize _ ?_ ?_,r⟩
  · let T := Over.mk ((M.toBase.app V).toFunctor.obj y.snd).down.as
    have hu : (1 : T ⟶ G).left = u := by
      rw [Hom.one_def, Over.comp_left, Over.toUnit_left]
      rfl
    exact (congrArg (fun x => ((x.app V).toFunctor.obj y).down.as) act.mulWhisker_fst).trans
      ((dmStackGroupAction_mulStack_point act V y.fst).trans
        ((groupSquareMultiplication_point G V y.fst (a := T.hom) (1 : T ⟶ G) 1
          (hu.trans hf.symm) (hu.trans hg.symm)).trans (by rw [one_mul])))
  · exact congrArg (fun x => (x.app V).toFunctor.obj y) act.mulWhisker_snd
  · exact (congrArg (fun x => ((x.app V).toFunctor.obj
      ((act.assoc.app V).toFunctor.obj y)).down.as) act.actWhisker_fst).trans
      ((congrArg (fun x => ((x.app V).toFunctor.obj y).down.as) act.assoc_fst).trans hf)
  · exact (congrArg (fun x => (x.app V).toFunctor.obj y) (equivariantLinearization_hbq _ G act)).trans
      ((congrArg (act.smul.app V).toFunctor.obj r).trans
        (congrArg (fun x => (x.app V).toFunctor.obj y.snd) act.one_smul))

end HodgeAtoms
