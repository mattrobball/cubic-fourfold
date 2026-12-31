module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.group_points
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.faces
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {F : StackInGroupoids.{u}}
  {p : StackInGroupoids.Hom F (schemeStack S)}

set_option backward.isDefEq.respectTransparency false

/-- A unit section of a torus product requires no action on its second factor. -/
theorem exists_actionOuterUnit (G : Over S) [GrpObj G] (Y : StackOver S) :
    ∃ w : StackInGroupoids.Hom Y.X (groupSchemeActionProduct G Y).X,
      w ≫ₛ actFst (G := G) Y.toBase = actionGroupOne (G := G) Y.toBase ∧
      w ≫ₛ groupSchemeActionProjectionPseudofunctor G Y = Pseudofunctor.StrongTrans.id _ := by
  let e := actionGroupOne (G := G) Y.toBase
  let i := Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor
  have h : e ≫ₛ groupToBase (G := G) = i ≫ₛ Y.toBase :=
    (actionGroupOne_base _).trans (Category.id_comp (obj := StackInGroupoids.{u}) Y.toBase).symm
  exact ⟨schemeStackPullbackPair (f := groupToBase (G := G)) (g := Y.toBase) e i h,
    schemeStackPullbackPair_fst _ _ h, schemeStackPullbackPair_snd _ _ h⟩

/-- The action nerve has a double unit which becomes the iterated unit after rebracketing. -/
theorem exists_actionDoubleUnit (a : DmStackGroupAction (G := G) F p)
    (w : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, p⟩).X
      (groupSchemeActionProduct G (groupSchemeActionProduct G ⟨F, p⟩)).X)
    (wf : w ≫ₛ actFst (G := G) (groupSchemeActionProduct G ⟨F, p⟩).toBase =
      actionGroupOne (G := G) (groupSchemeActionProduct G ⟨F, p⟩).toBase)
    (ws : w ≫ₛ groupSchemeActionProjectionPseudofunctor G (groupSchemeActionProduct G ⟨F, p⟩) =
      Pseudofunctor.StrongTrans.id _) :
    ∃ s : StackInGroupoids.Hom F (tripDom (G := G) p),
      s ≫ₛ a.faceDrop = a.unitMap ∧ s ≫ₛ a.mulWhisker = a.unitMap ∧
      s ≫ₛ (a.assoc ≫ₛ a.actWhisker) = a.unitMap ∧ s ≫ₛ a.assoc = a.unitMap ≫ₛ w := by
  obtain ⟨d, _, _, _, ⟨d₀, d₂, d₁⟩, _⟩ := exists_actionDegeneracies a
  let s := a.unitMap ≫ₛ d
  have s₀ : s ≫ₛ a.faceDrop = a.unitMap := by
    dsimp only [s]
    rw [strongTrans_vcomp_assoc, d₀, ← strongTrans_vcomp_assoc, a.unitMap_snd]
    exact Category.id_comp (obj := StackInGroupoids.{u}) _
  have s₂ : s ≫ₛ (a.assoc ≫ₛ a.actWhisker) = a.unitMap := by
    dsimp only [s]
    rw [strongTrans_vcomp_assoc, d₂]
    exact Category.comp_id (obj := StackInGroupoids.{u}) _
  refine ⟨s, s₀, ?_, s₂, ?_⟩
  · dsimp only [s]
    rw [strongTrans_vcomp_assoc, d₁]
    exact Category.comp_id (obj := StackInGroupoids.{u}) _
  have hb : a.unitMap ≫ₛ (groupSchemeActionProduct G ⟨F, p⟩).toBase = p := by
    change a.unitMap ≫ₛ groupSchemeActionProjectionPseudofunctor G ⟨F, p⟩ ≫ₛ p = p
    rw [← strongTrans_vcomp_assoc, a.unitMap_snd]
    exact Category.id_comp (obj := StackInGroupoids.{u}) _
  apply equivariantLinearization_hbq_action_product_hom_ext (G := G) (X := (groupSchemeActionProduct G ⟨F, p⟩).X) (toBase := (groupSchemeActionProduct G ⟨F, p⟩).toBase)
  · rw [strongTrans_vcomp_assoc a.unitMap w, wf, actionGroupOne_def, ← strongTrans_vcomp_assoc a.unitMap (groupSchemeActionProduct G ⟨F, p⟩).toBase, hb]
    refine Eq.trans ?_ a.unitMap_fst
    refine (congrArg (fun f => (s ≫ₛ a.assoc) ≫ₛ f) a.actWhisker_fst.symm).trans ?_
    rw [← strongTrans_vcomp_assoc, strongTrans_vcomp_assoc s a.assoc, s₂]
  · have ha : a.assoc ≫ₛ groupSchemeActionProjectionPseudofunctor G (groupSchemeActionProduct G ⟨F, p⟩) =
        a.faceDrop := equivariantLinearization_hbq_action_product_hom_ext
      (a.assoc_snd_fst.trans a.faceDrop_fst.symm) (a.assoc_snd_snd.trans a.faceDrop_snd.symm)
    rw [strongTrans_vcomp_assoc s, ha, s₀, strongTrans_vcomp_assoc a.unitMap w, ws]
    exact (Category.comp_id (obj := StackInGroupoids.{u}) _).symm

end HodgeAtoms
