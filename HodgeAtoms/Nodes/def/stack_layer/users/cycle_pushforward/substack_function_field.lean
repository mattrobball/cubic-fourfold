module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_subcategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# The function field of an integral closed substack

New-layer restatement (stacks over a base scheme `S`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old file `…/cycle_pushforward/substack_function_field.lean` (stated
there over `Spec ℂ` at universe 0). Nothing here uses the complex numbers. The coarse space is
chosen from `coarseModuliSpace_exists` over a separated Noetherian base. The old `ℂ`-algebra
isomorphism of function fields becomes a ring isomorphism, determined by its compatibility with the
two open immersions.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory







/-- Evaluate the coarse point preimage on a point represented by a scheme object. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_preimage_of_obj"]
theorem coarseOpenPointPreimage_ofObj {F : StackInGroupoids.{u}} {M : SchemePresheaf.{u}}
    (π : F.toSchPseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M)) {V : Scheme.{u}}
    (j : yoneda.obj V ⟶ M) (T : Scheme.{u})
    (z : F.toSchPseudofunctor.obj (.mk (op T))) (t : T) :
    StackPoints.ofObj z t ∈ coarseOpenPointPreimage π j ↔
      Points.mk ⟨Spec (T.residueField t),
        ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        pt M ((π.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj
          ((F.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj z))⟩ ∈
        Set.range (Points.map j) := by
  classical
  change coarseOpenPointMap π (StackPoints.ofObj z t) ∈ Set.range (Points.map j) ↔ _
  simp only [coarseOpenPointMap, StackPoints.ofObj,
    ← HodgeAtoms.Stack.StackPoints.mk_eq_quot_mk,
    HodgeAtoms.Stack.StackPoints.lift_mk]

section CoarsePairGerm

variable {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X)


end CoarsePairGerm




/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_pullback_point_membership"]
theorem coarsePairPullback_pointMembership {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (V : Scheme.{u}) (j : yoneda.obj V ⟶ M.obj)
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V)
    (hOpenDense : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)) ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)))
    (S : denseOpenEtaleSubcategory W.W.toStack
      ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩)
    (T : Scheme.{u}) (g : yoneda.obj T ⟶ S.1.V.obj) (t : T) :
    Points.map (g ≫ homOfStrongTrans (X := S.1.V.obj) (Y := M.obj)
      (S.1.v.vcomp π)) (schemePoint T t) ∈ Set.range (Points.map (yoneda.map i ≫ j)) := by
  classical
  let jU : yoneda.obj U.1 ⟶ M.obj := yoneda.map i ≫ j
  let gA : AlgSpace.ofScheme.obj T ⟶ S.1.V := ⟨g⟩
  have hmem : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v) t ∈
      coarseOpenPointPreimage (M := M.obj) π jU := by
    exact S.2 T gA t
  have hrange : coarseOpenPointMap π
      (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v) t) ∈
      Set.range (Points.map jU) := by
    exact hmem
  have heq : Points.map (g ≫ homOfStrongTrans (X := S.1.V.obj) (Y := M.obj)
        (S.1.v.vcomp π)) (schemePoint T t) =
      coarseOpenPointMap π
        (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v) t) := by
    have hmap : g ≫ homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π) =
        homOfStrongTrans ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v).vcomp π) := by
      ext c x
      rfl
    have hscheme : Points.map (homOfStrongTrans
        ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v).vcomp π)) (schemePoint T t) =
        coarseOpenPointMap π
          (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v) t) := by
      let c := T.fromSpecResidueField t
      have hL : Points.map (homOfStrongTrans
          ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v).vcomp π)) (schemePoint T t) =
          Points.mk ⟨Spec (T.residueField t),
            ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (homOfStrongTrans ((Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v).vcomp π)).app
              (op (Spec (T.residueField t))) c⟩ := by
        rw [schemePoint_eq]
        exact Points.map_mk _ _
      have hR : coarseOpenPointMap π
          (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v) t) =
          Points.mk ⟨Spec (T.residueField t),
            ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            pt M.obj ((π.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
                (((Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom gA.hom)
                  S.1.v).app ⟨op T⟩).toFunctor.obj
                  (ULift.up (Discrete.mk (𝟙 T))))))⟩ := by
        change coarseOpenPointMap π (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v) t) =
          Points.mk ⟨Spec (T.residueField t),
            ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            pt M.obj ((π.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
                (((Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom gA.hom)
                  S.1.v).app ⟨op T⟩).toFunctor.obj
                  (ULift.up (Discrete.mk (𝟙 T))))))⟩
        simp only [coarseOpenPointMap, StackPoints.ofScheme, StackPoints.ofObj,
          ← HodgeAtoms.Stack.StackPoints.mk_eq_quot_mk, HodgeAtoms.Stack.StackPoints.lift_mk]
        rfl
      rw [hL, hR]
      congr 1
      refine congrArg (FieldPoint.mk (Spec (T.residueField t))
        ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩) ?_
      let idObj : (CategoryTheory.Pseudofunctor.ofPresheaf
          (AlgSpace.ofScheme.obj T).obj).obj ⟨op T⟩ :=
        ULift.up (Discrete.mk (𝟙 T))
      let cObj : (CategoryTheory.Pseudofunctor.ofPresheaf
          (AlgSpace.ofScheme.obj T).obj).obj ⟨op (Spec (T.residueField t))⟩ :=
        ULift.up (Discrete.mk c)
      have discSub : ∀ (P : SchemePresheaf.{u}) (S : Scheme.{u})
          (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op S⟩)
          (f₁ f₂ : x ⟶ y), f₁ = f₂ := by
        intro P S x y f₁ f₂
        cases f₁; cases f₂; congr
      have hcomp_id : ((CategoryTheory.Pseudofunctor.ofPresheaf
          (AlgSpace.ofScheme.obj T).obj).map c.op.toLoc).toFunctor.obj idObj ≅
          cObj :=
        ⟨homOfEq (yoneda.obj T) (Category.comp_id c),
          homOfEq (yoneda.obj T) (Category.comp_id c).symm,
          discSub _ _ _ _ _ _, discSub _ _ _ _ _ _⟩
      have hnat := (Cat.Hom.toNatIso
        ((Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v).naturality
          c.op.toLoc)).inv.app idObj
      exact (hom_eq M.obj ((π.app ⟨op (Spec (T.residueField t))⟩).toFunctor.map
        (hnat ≫ ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom gA.hom) S.1.v).app
            ⟨op (Spec (T.residueField t))⟩).toFunctor.map hcomp_id.hom))).symm
    rw [hmap]
    exact hscheme
  rw [heq]
  exact hrange


end HodgeAtoms.Stack
