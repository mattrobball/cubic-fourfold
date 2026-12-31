module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

/-!
# Group identities for maps into the stack of a group scheme
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X W : StackInGroupoids.{u}}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}

local notation "gB" => groupToBase (G := G)
local notation "pair(" A "," B "," h ")" => schemeStackPullbackPair (f := gB) (g := gB) A B h

/-- The scheme point of the value of a map into the stack of a scheme. -/
private noncomputable abbrev ptOf {Y : Scheme.{u}} (A : StackInGroupoids.Hom W (schemeStack Y))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : W.toSchPseudofunctor.obj V) : V.as.unop ⟶ Y :=
  ((A.app V).toFunctor.obj x).down.as

private theorem eq_of_ptOf {Y : Scheme.{u}} {A B : StackInGroupoids.Hom W (schemeStack Y)}
    (h : ∀ V x, ptOf A V x = ptOf B V x) : A = B :=
  strongTrans_eq_of_pt (P := yoneda.obj Y) fun V x => h (.mk (op V)) x

omit [GrpObj G] in
private theorem ptOf_base (A : StackInGroupoids.Hom W (schemeStack G.left)) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : W.toSchPseudofunctor.obj V) :
    ptOf (A ≫ₛ gB) V x = ptOf A V x ≫ G.hom :=
  schemeStackMap_point_down_as G.hom V _

private theorem ptOf_map {Y Z : Scheme.{u}} (A : StackInGroupoids.Hom W (schemeStack Y))
    (φ : Y ⟶ Z) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : W.toSchPseudofunctor.obj V) : ptOf (A ≫ₛ schemeStackMap φ) V x = ptOf A V x ≫ φ :=
  schemeStackMap_point_down_as φ V _

private theorem ptOf_mul (a : DmStackGroupAction (G := G) X toBase)
    (A B : StackInGroupoids.Hom W (schemeStack G.left)) (h : A ≫ₛ gB = B ≫ₛ gB) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : W.toSchPseudofunctor.obj V)
    {s : V.as.unop ⟶ S} (g₁ g₂ : Over.mk s ⟶ G)
    (h₁ : g₁.left = ptOf A V x) (h₂ : g₂.left = ptOf B V x) :
    ptOf (pair(A, B, h) ≫ₛ a.mulStack) V x = (g₁ * g₂).left :=
  (dmStackGroupAction_mulStack_point a V _).trans
    (groupSquareMultiplication_point G V _ g₁ g₂ h₁ h₂)

/-- The point of `G` over `s` given by a map into the stack of `G`. -/
private noncomputable abbrev overPt (A : StackInGroupoids.Hom W (schemeStack G.left)) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : W.toSchPseudofunctor.obj V)
    {s : V.as.unop ⟶ S} (hs : ptOf (A ≫ₛ gB) V x = s) : Over.mk s ⟶ G :=
  Over.homMk (ptOf A V x) ((ptOf_base A V x).symm.trans hs)

/-- Multiplication of three maps into a group scheme is associative. -/
theorem actionGroupMul_assoc (a : DmStackGroupAction (G := G) X toBase)
    (A B C : StackInGroupoids.Hom W (schemeStack G.left))
    (hAB : A ≫ₛ gB = B ≫ₛ gB) (hBC : B ≫ₛ gB = C ≫ₛ gB)
    (h₁ : (pair(A, B, hAB) ≫ₛ a.mulStack) ≫ₛ gB = C ≫ₛ gB)
    (h₂ : A ≫ₛ gB = (pair(B, C, hBC) ≫ₛ a.mulStack) ≫ₛ gB) :
    pair(pair(A, B, hAB) ≫ₛ a.mulStack, C, h₁) ≫ₛ a.mulStack =
      pair(A, pair(B, C, hBC) ≫ₛ a.mulStack, h₂) ≫ₛ a.mulStack := by
  refine eq_of_ptOf fun V x => ?_
  let gA := overPt A V x rfl
  let gb := overPt B V x (congrArg (fun t => ptOf t V x) hAB).symm
  let gc := overPt C V x (congrArg (fun t => ptOf t V x) (hAB.trans hBC)).symm
  rw [ptOf_mul a _ _ h₁ V x (gA * gb) gc (ptOf_mul a A B hAB V x gA gb rfl rfl).symm rfl,
    ptOf_mul a _ _ h₂ V x gA (gb * gc) rfl (ptOf_mul a B C hBC V x gb gc rfl rfl).symm, mul_assoc]

/-- The constant map with value the unit of the group. -/
noncomputable def actionGroupOne (t : StackInGroupoids.Hom W (schemeStack S)) :
    StackInGroupoids.Hom W (schemeStack G.left) :=
  t ≫ₛ schemeStackMap ((Over.forget S).map η[G])

theorem actionGroupOne_def (t : StackInGroupoids.Hom W (schemeStack S)) :
    actionGroupOne (G := G) t = t ≫ₛ schemeStackMap ((Over.forget S).map η[G]) := by
  rw [actionGroupOne]

/-- The inverse of a map into the group scheme. -/
noncomputable def actionGroupInv (A : StackInGroupoids.Hom W (schemeStack G.left)) :
    StackInGroupoids.Hom W (schemeStack G.left) :=
  A ≫ₛ schemeStackMap ((Over.forget S).map ι[G])

theorem actionGroupInv_def (A : StackInGroupoids.Hom W (schemeStack G.left)) :
    actionGroupInv A = A ≫ₛ schemeStackMap ((Over.forget S).map ι[G]) := by
  rw [actionGroupInv]

private theorem ptOf_one (t : StackInGroupoids.Hom W (schemeStack S)) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : W.toSchPseudofunctor.obj V)
    {s : V.as.unop ⟶ S} (hs : ptOf t V x = s) :
    ptOf (actionGroupOne (G := G) t) V x = (1 : Over.mk s ⟶ G).left := by
  subst hs
  refine (ptOf_map t _ V x).trans ?_
  rw [Hom.one_def]
  rfl

private theorem ptOf_inv (A : StackInGroupoids.Hom W (schemeStack G.left)) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : W.toSchPseudofunctor.obj V)
    {s : V.as.unop ⟶ S} (g : Over.mk s ⟶ G) (h : g.left = ptOf A V x) :
    ptOf (actionGroupInv A) V x = (g⁻¹).left := by
  refine (ptOf_map A _ V x).trans ?_
  rw [Hom.inv_def, ← h]
  rfl

theorem actionGroupOne_base (t : StackInGroupoids.Hom W (schemeStack S)) :
    actionGroupOne (G := G) t ≫ₛ gB = t := by
  refine eq_of_ptOf fun V x => ?_
  rw [ptOf_base, ptOf_one t V x rfl]
  exact Over.w _

theorem actionGroupInv_base (A : StackInGroupoids.Hom W (schemeStack G.left)) :
    actionGroupInv A ≫ₛ gB = A ≫ₛ gB := by
  refine eq_of_ptOf fun V x => ?_
  rw [ptOf_base, ptOf_inv A V x (overPt A V x rfl) rfl]
  exact Over.w _

/-- The unit is neutral on the right. -/
theorem actionGroupMul_one (a : DmStackGroupAction (G := G) X toBase)
    (A : StackInGroupoids.Hom W (schemeStack G.left)) (t : StackInGroupoids.Hom W (schemeStack S))
    (h : A ≫ₛ gB = actionGroupOne t ≫ₛ gB) :
    pair(A, actionGroupOne t, h) ≫ₛ a.mulStack = A := by
  refine eq_of_ptOf fun V x => ?_
  have ht : ptOf t V x = ptOf (A ≫ₛ gB) V x :=
    (congrArg (fun k => ptOf k V x) (h.trans (actionGroupOne_base t))).symm
  rw [ptOf_mul a _ _ h V x (overPt A V x rfl) 1 rfl (ptOf_one t V x ht).symm, mul_one]
  rfl

/-- The inverse is a left inverse. -/
theorem actionGroupInv_mul (a : DmStackGroupAction (G := G) X toBase)
    (A : StackInGroupoids.Hom W (schemeStack G.left))
    (h : actionGroupInv A ≫ₛ gB = A ≫ₛ gB) :
    pair(actionGroupInv A, A, h) ≫ₛ a.mulStack = actionGroupOne (A ≫ₛ gB) := by
  refine eq_of_ptOf fun V x => ?_
  let g := overPt A V x rfl
  rw [ptOf_mul a _ _ h V x g⁻¹ g (ptOf_inv A V x g rfl).symm rfl, inv_mul_cancel,
    ptOf_one _ V x rfl]

/-- The inverse is a right inverse. -/
theorem actionGroupMul_inv (a : DmStackGroupAction (G := G) X toBase)
    (A : StackInGroupoids.Hom W (schemeStack G.left))
    (h : A ≫ₛ gB = actionGroupInv A ≫ₛ gB) :
    pair(A, actionGroupInv A, h) ≫ₛ a.mulStack = actionGroupOne (A ≫ₛ gB) := by
  refine eq_of_ptOf fun V x => ?_
  let g := overPt A V x rfl
  rw [ptOf_mul a _ _ h V x g g⁻¹ rfl (ptOf_inv A V x g rfl).symm, mul_inv_cancel,
    ptOf_one _ V x rfl]

end HodgeAtoms
