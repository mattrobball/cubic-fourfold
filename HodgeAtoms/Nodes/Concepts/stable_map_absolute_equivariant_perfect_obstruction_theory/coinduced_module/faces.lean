module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.group_points
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.nerve_faces
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# Strict face and degeneracy maps of the nerve of a group action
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
  {tB : StackInGroupoids.Hom X (schemeStack S)}

local notation "gB" => groupToBase (G := G)
local notation "pair(" A "," B "," h ")" => schemeStackPullbackPair (f := gB) (g := gB) A B h
set_option quotPrecheck false in
local notation "prod(" t ")" => Stack.StackOver.X (groupSchemeActionProduct G ⟨_, t⟩)
set_option quotPrecheck false in
local notation "pr(" t ")" => groupSchemeActionProjectionPseudofunctor G ⟨_, t⟩

private theorem va {A B C D : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B)
    (g : StackInGroupoids.Hom B C) (h : StackInGroupoids.Hom C D) :
    (f ≫ₛ g) ≫ₛ h = f ≫ₛ (g ≫ₛ h) := Category.assoc (obj := StackInGroupoids.{u}) f g h

/-- The two maps of a fibre product over a scheme to the base are equal. -/
private theorem base_comm {F H : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F (schemeStack S))
    (g : StackInGroupoids.Hom H (schemeStack S)) :
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g :
        StackInGroupoids.Hom (twoFibreProductStack f g) F) ≫ₛ f =
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :
        StackInGroupoids.Hom (twoFibreProductStack f g) H) ≫ₛ g :=
  strongTrans_eq_of_pt (P := yoneda.obj S) fun _ x => Discrete.eq_of_hom x.iso.hom

variable (a : DmStackGroupAction (G := G) X tB)

private theorem b_fst : a.assoc ≫ₛ a.actWhisker ≫ₛ actFst (G := G) tB =
    tripFst tB ≫ₛ gSqFst (G := G) := by
  rw [a.actWhisker_fst]
  exact a.assoc_fst

/-- Two group coordinates of a map to the triple product. -/
private theorem trip_pair (t : StackInGroupoids.Hom W (tripDom (G := G) tB))
    {A B : StackInGroupoids.Hom W (schemeStack G.left)} (h : A ≫ₛ gB = B ≫ₛ gB)
    (hA : t ≫ₛ a.assoc ≫ₛ a.actWhisker ≫ₛ actFst (G := G) tB = A)
    (hB : t ≫ₛ a.faceDrop ≫ₛ actFst (G := G) tB = B) :
    t ≫ₛ tripFst (G := G) tB = pair(A, B, h) := by
  have h₁ : (t ≫ₛ tripFst (G := G) tB) ≫ₛ gSqFst (G := G) = A := by
    rw [va, ← b_fst a, hA]
  have h₂ : (t ≫ₛ tripFst (G := G) tB) ≫ₛ gSqSnd (G := G) = B := by
    rw [va, ← a.faceDrop_fst, hB]
  exact equivariantLinearization_hbq_action_product_hom_ext (toBase := gB)
    (h₁.trans (schemeStackPullbackPair_fst A B h).symm)
    (h₂.trans (schemeStackPullbackPair_snd A B h).symm)

private theorem m_fst (t : StackInGroupoids.Hom W (tripDom (G := G) tB))
    (h : (t ≫ₛ (a.assoc ≫ₛ a.actWhisker) ≫ₛ actFst (G := G) tB) ≫ₛ gB =
      (t ≫ₛ a.faceDrop ≫ₛ actFst (G := G) tB) ≫ₛ gB) :
    t ≫ₛ a.mulWhisker ≫ₛ actFst (G := G) tB =
      pair(t ≫ₛ (a.assoc ≫ₛ a.actWhisker) ≫ₛ actFst (G := G) tB,
        t ≫ₛ a.faceDrop ≫ₛ actFst (G := G) tB, h) ≫ₛ a.mulStack := by
  rw [a.mulWhisker_fst, ← trip_pair a t h (by rw [va]) rfl, va]

private theorem exists_triple (A B : StackInGroupoids.Hom W (schemeStack G.left))
    (x : StackInGroupoids.Hom W X) (hA : A ≫ₛ gB = x ≫ₛ tB) (hB : B ≫ₛ gB = x ≫ₛ tB) :
    ∃ t : StackInGroupoids.Hom W (tripDom (G := G) tB),
      t ≫ₛ (a.assoc ≫ₛ a.actWhisker) ≫ₛ actFst (G := G) tB = A ∧
      t ≫ₛ a.faceDrop ≫ₛ actFst (G := G) tB = B ∧ t ≫ₛ a.faceDrop ≫ₛ pr(tB) = x := by
  have h₁ := schemeStackPullbackPair_fst (f := gB) (g := gB) A B (hA.trans hB.symm)
  have h₂ := schemeStackPullbackPair_snd (f := gB) (g := gB) A B (hA.trans hB.symm)
  have h : pair(A, B, hA.trans hB.symm) ≫ₛ gSqToS (G := G) = x ≫ₛ tB := by
    refine (va _ _ _).symm.trans ?_
    refine Eq.trans ?_ hA
    exact congrArg (· ≫ₛ gB) h₁
  have k₁ := schemeStackPullbackPair_fst (f := gSqToS (G := G)) (g := tB) _ x h
  have k₂ := schemeStackPullbackPair_snd (f := gSqToS (G := G)) (g := tB) _ x h
  refine ⟨schemeStackPullbackPair (f := gSqToS (G := G)) (g := tB) _ x h, ?_, ?_, ?_⟩
  · rw [va a.assoc, b_fst a, ← va]
    exact (congrArg (· ≫ₛ gSqFst (G := G)) k₁).trans h₁
  · rw [a.faceDrop_fst, ← va]
    exact (congrArg (· ≫ₛ gSqSnd (G := G)) k₁).trans h₂
  · rw [a.faceDrop_snd]
    exact k₂

/-- The faces of a group action on a stack are the faces of an action in the category of
stacks. -/
private theorem nerveFaces : ActionNerveFaces (C := StackInGroupoids.{u}) gB tB
    (actFst (G := G) tB) pr(tB) a.smul (a.assoc ≫ₛ a.actWhisker) a.faceDrop a.mulWhisker
    (fun A B h => pair(A, B, h) ≫ₛ a.mulStack) where
  g_base := base_comm gB tB
  a_base := a.smul_over
  ext _ _ h₁ h₂ := equivariantLinearization_hbq_action_product_hom_ext h₁ h₂
  b_p := equivariantLinearization_hbq S G a
  m_p := a.mulWhisker_snd.trans a.faceDrop_snd.symm
  m_a := a.mul_smul
  m_g t h := m_fst a t h
  triple A B x hA hB := exists_triple a A B x hA hB
  assoc A B D hAB hBD h₁ h₂ := actionGroupMul_assoc a A B D hAB hBD h₁ h₂

/-- The three further maps from the quadruple product `G ×_S T` to the triple product `T` of an
action, with the simplicial identities they satisfy together with the projection to `T`. -/
theorem exists_actionQuadrupleFaces :
    let b := a.assoc ≫ₛ a.actWhisker
    let tS : StackInGroupoids.Hom (tripDom (G := G) tB) (schemeStack S) := (b ≫ₛ a.smul) ≫ₛ tB
    let r : StackInGroupoids.Hom prod(tS) (tripDom (G := G) tB) := pr(tS)
    ∃ m' b' n : StackInGroupoids.Hom prod(tS) (tripDom (G := G) tB),
      r ≫ₛ b = b' ≫ₛ a.faceDrop ∧ r ≫ₛ a.mulWhisker = m' ≫ₛ a.faceDrop ∧ m' ≫ₛ b = b' ≫ₛ b ∧
      b' ≫ₛ a.mulWhisker = n ≫ₛ b ∧ n ≫ₛ a.faceDrop = r ≫ₛ a.faceDrop ∧
      n ≫ₛ a.mulWhisker = m' ≫ₛ a.mulWhisker ∧
      (m' ≫ₛ b) ≫ₛ actFst (G := G) tB = actFst (G := G) tS := by
  intro b tS r
  exact (nerveFaces a).exists_quadruple r (actFst (G := G) tS) (base_comm gB tS)

/-- Maps from the action product to the triple product given by `(g, 1, x)`, `(g⁻¹, g, x)` and
`(g, g⁻¹, g x)`, with their faces. -/
theorem exists_actionDegeneracies :
    let b := a.assoc ≫ₛ a.actWhisker
    ∃ (s₀ s₁ s₂ : StackInGroupoids.Hom prod(tB) (tripDom (G := G) tB))
      (i : StackInGroupoids.Hom prod(tB) prod(tB)),
      (s₀ ≫ₛ a.faceDrop = pr(tB) ≫ₛ a.unitMap ∧ s₀ ≫ₛ b = Pseudofunctor.StrongTrans.id _ ∧
        s₀ ≫ₛ a.mulWhisker = Pseudofunctor.StrongTrans.id _) ∧
      (s₁ ≫ₛ a.faceDrop = Pseudofunctor.StrongTrans.id _ ∧ s₁ ≫ₛ b = i ∧
        s₁ ≫ₛ a.mulWhisker = pr(tB) ≫ₛ a.unitMap) ∧
      (s₂ ≫ₛ a.faceDrop = i ∧ s₂ ≫ₛ b = Pseudofunctor.StrongTrans.id _ ∧
        s₂ ≫ₛ a.mulWhisker = a.smul ≫ₛ a.unitMap) ∧
      i ≫ₛ pr(tB) = a.smul ∧ i ≫ₛ a.smul = pr(tB) := by
  intro b
  refine (nerveFaces a).exists_degeneracies
    (schemeStackMap ((Over.forget S).map η[G])) ?_ (schemeStackMap ((Over.forget S).map ι[G])) ?_
    ?_ ?_ ?_ a.unitMap a.unitMap_fst a.unitMap_snd a.one_smul
  · exact (congrArg (· ≫ₛ gB) ((actionGroupOne_def _).trans
      (Category.id_comp (obj := StackInGroupoids.{u}) _))).symm.trans (actionGroupOne_base _)
  · exact (congrArg (· ≫ₛ gB) ((actionGroupInv_def _).trans
      (Category.id_comp (obj := StackInGroupoids.{u}) _))).symm.trans
        ((actionGroupInv_base (Pseudofunctor.StrongTrans.id _)).trans
          (Category.id_comp (obj := StackInGroupoids.{u}) _))
  · intro W A t h
    have k := actionGroupMul_one a A t
    simp only [actionGroupOne_def] at k
    exact k h
  · intro W A h
    have k := actionGroupInv_mul a A
    simp only [actionGroupOne_def, actionGroupInv_def] at k
    exact k h
  · intro W A h
    have k := actionGroupMul_inv a A
    simp only [actionGroupOne_def, actionGroupInv_def] at k
    exact k h

end HodgeAtoms
