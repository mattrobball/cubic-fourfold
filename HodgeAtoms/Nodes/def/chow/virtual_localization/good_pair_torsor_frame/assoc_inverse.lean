module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {F : StackInGroupoids.{u}}
attribute [local instance] Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

theorem exists_actionAssocInverse {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {F : StackInGroupoids.{u}} {p : StackInGroupoids.Hom F (schemeStack S)}
    (a : DmStackGroupAction (G := G) F p) :
    ∃ r : StackInGroupoids.Hom (groupSchemeActionProduct G (groupSchemeActionProduct G ⟨F, p⟩)).X
        (tripDom (G := G) p),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (a.assoc.vcomp r)
        (Pseudofunctor.StrongTrans.id (tripDom (G := G) p).toSchPseudofunctor)) := by
  let b := groupToBase (G := G)
  let P := groupSchemeActionProduct G ⟨F, p⟩
  let W := (groupSchemeActionProduct G P).X
  let A : StackInGroupoids.Hom W (schemeStack G.left) := actFst (G := G) P.toBase
  let y : StackInGroupoids.Hom W P.X := groupSchemeActionProjectionPseudofunctor G P
  let B := y ≫ₛ actFst (G := G) p
  let x := y ≫ₛ groupSchemeActionProjectionPseudofunctor G ⟨F, p⟩
  have hA : A ≫ₛ b = x ≫ₛ p := by
    unfold x
    rw [strongTrans_vcomp_assoc]
    exact strongTrans_eq_of_pt (P := yoneda.obj S) fun _ z => Discrete.eq_of_hom z.iso.hom
  have hB : B ≫ₛ b = x ≫ₛ p := by
    unfold B x
    rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc y _ p]
    exact congrArg (y ≫ₛ ·) (show actFst (G := G) p ≫ₛ b =
        groupSchemeActionProjectionPseudofunctor G ⟨F, p⟩ ≫ₛ p from
      strongTrans_eq_of_pt (P := yoneda.obj S) fun _ z => Discrete.eq_of_hom z.iso.hom)
  let q := schemeStackPullbackPair (f := b) (g := b) A B (hA.trans hB.symm)
  have q₁ := schemeStackPullbackPair_fst (f := b) (g := b) A B (hA.trans hB.symm)
  have q₂ := schemeStackPullbackPair_snd (f := b) (g := b) A B (hA.trans hB.symm)
  have h : q ≫ₛ gSqToS (G := G) = x ≫ₛ p :=
    (strongTrans_vcomp_assoc q (gSqFst (G := G)) b).symm.trans
      ((congrArg (· ≫ₛ b) q₁).trans hA)
  let r := schemeStackPullbackPair (f := gSqToS (G := G)) (g := p) q x h
  have r₁ := schemeStackPullbackPair_fst (f := gSqToS (G := G)) (g := p) q x h
  have r₂ := schemeStackPullbackPair_snd (f := gSqToS (G := G)) (g := p) q x h
  have hq : a.assoc ≫ₛ q = tripFst (G := G) p := by
    apply equivariantLinearization_hbq_action_product_hom_ext (G := G) (toBase := b)
    · exact (strongTrans_vcomp_assoc a.assoc q (gSqFst (G := G))).trans
        ((congrArg (a.assoc ≫ₛ ·) q₁).trans a.assoc_fst)
    · exact (strongTrans_vcomp_assoc a.assoc q (gSqSnd (G := G))).trans
        ((congrArg (a.assoc ≫ₛ ·) q₂).trans
          ((strongTrans_vcomp_assoc a.assoc y (actFst (G := G) p)).symm.trans a.assoc_snd_fst))
  let D := tripDom (G := G) p
  have hi (Z : StackInGroupoids.{u}) (t : StackInGroupoids.Hom D Z) :
      Pseudofunctor.StrongTrans.id D.toSchPseudofunctor ≫ₛ t = t :=
    @Category.id_comp StackInGroupoids.{u} _ D Z t
  refine ⟨r, ⟨twoFibreProductHomIso (gSqToS (G := G)) p (eqToIso ?_) (eqToIso ?_)⟩⟩
  · exact (strongTrans_vcomp_assoc a.assoc r (tripFst (G := G) p)).trans
      ((congrArg (a.assoc ≫ₛ ·) r₁).trans (hq.trans (hi _ _).symm))
  · let t : StackInGroupoids.Hom D F := TauCeti.Stack.twoFiberProduct.snd (gSqToS (G := G)) p
    exact (strongTrans_vcomp_assoc a.assoc r t).trans
      ((congrArg (a.assoc ≫ₛ ·) r₂).trans
        ((strongTrans_vcomp_assoc a.assoc y
          (groupSchemeActionProjectionPseudofunctor G ⟨F, p⟩)).symm.trans
            (a.assoc_snd_snd.trans (hi _ t).symm)))

end HodgeAtoms
