module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_target_action
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

/-- The translated and untranslated target maps lie over the corresponding
faces of the trivial action on the base. -/
theorem associatedTargetActionFaces {S : Scheme.{0}} (T : Grp (Over S)) (U X : Over S)
    [ModObj T.X U] [ModObj T.X X] :
    let M : StackOver S := ⟨schemeStack X.left, schemeStackMap X.hom⟩
    let B : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let act := (schemeTargetAction T X).choose
    let P := U ⊗ X
    let V := T.X ⊗ U
    let A := T.X ⊗ P
    let a := schemeStackMap (snd T.X P).left
    let a' := schemeStackMap (lift (T.X ◁ fst U X ≫ γ[T.X,U]) (T.X ◁ snd U X ≫ γ[T.X,X])).left
    let w := schemeStackMap (T.X ◁ fst U X).left
    let p := schemeStackMap (snd U X).left
    let s := groupSchemeActionProjectionPseudofunctor T.X M
    let s₀ := groupSchemeActionProjectionPseudofunctor T.X B
    ∀ {b : DmStackGroupAction (G := T.X) B.X B.toBase}
      (pY : EquivariantDmStackMorphism M.X B.X M.toBase B.toBase M.toBase act b),
    ∃ (t : StackInGroupoids.Hom (schemeStack A.left) (groupSchemeActionProduct T.X M).X)
      (v : StackInGroupoids.Hom (schemeStack V.left) (groupSchemeActionProduct T.X B).X),
      t ≫ₛ actFst (G := T.X) M.toBase = schemeStackMap (fst T.X P).left ∧
      t ≫ₛ s = a ≫ₛ p ∧
      t ≫ₛ act.smul = a' ≫ₛ p ∧
      t ≫ₛ pY.onProduct = w ≫ₛ v ∧
      v ≫ₛ s₀ = schemeStackMap V.hom := by
  intro M B act P V A a a' w p s s₀ b pY
  obtain ⟨t,hf,hs,ha⟩ := associatedTargetActionLift T X (fst T.X P) (snd T.X P ≫ snd U X)
  have hv : (schemeStackMap (fst T.X U).left) ≫ₛ schemeStackMap T.X.hom =
      schemeStackMap V.hom ≫ₛ B.toBase := by
    rw [← schemeStackMap_comp_eq, Over.w]
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro D z
    rfl
  let v : StackInGroupoids.Hom (schemeStack V.left) (groupSchemeActionProduct T.X B).X :=
    schemeStackPullbackPair (f := schemeStackMap T.X.hom) (g := B.toBase)
      (schemeStackMap (fst T.X U).left) (schemeStackMap V.hom) hv
  have hvf : v ≫ₛ actFst (G := T.X) B.toBase = schemeStackMap (fst T.X U).left :=
    schemeStackPullbackPair_fst _ _ hv
  have hvs : v ≫ₛ s₀ = schemeStackMap V.hom := schemeStackPullbackPair_snd _ _ hv
  have hts : t ≫ₛ s = a ≫ₛ p := hs.trans (schemeStackMap_comp_eq _ _)
  refine ⟨t,v,hf,hts,?_,?_,hvs⟩
  · refine ha.trans ?_
    dsimp only [a',p]
    rw [← schemeStackMap_comp_eq, ← Over.comp_left, lift_snd]
    have e : lift (fst T.X P) (snd T.X P ≫ snd U X) = T.X ◁ snd U X := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [P]
    change schemeStackMap (lift (fst T.X P) (snd T.X P ≫ snd U X) ≫ γ[T.X,X]).left = _
    rw [e]
  apply equivariantLinearization_hbq_action_product_hom_ext (G := T.X) (X := B.X)
    (toBase := B.toBase)
  · rw [strongTrans_vcomp_assoc, pY.onProduct_fst, strongTrans_vcomp_assoc, hvf, hf]
    dsimp only [w]
    rw [← schemeStackMap_comp_eq, ← Over.comp_left, whiskerLeft_fst]
  · rw [strongTrans_vcomp_assoc, pY.onProduct_snd, ← strongTrans_vcomp_assoc,
      strongTrans_vcomp_assoc w, hvs, hts]
    dsimp only [a,p,w,M]
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq,
      ← Over.comp_left, Over.w, Over.w]

end HodgeAtoms
