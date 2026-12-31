module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A scheme test of the relative diagonal embeds as a closed subspace of the relative Isom
space of the two source objects when the target stack is separated over the base. -/
@[blueprint "relative_diagonal_test_closed_in_source_isom"]
theorem relativeDiagonalTest_closedIn_sourceIsom {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsAlgebraicStack X.X) (hY : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (p : StackOver.Hom X Y)
    (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (hcompat : eA.hom ▷ p.left = (α_ δ (TauCeti.Stack.twoFiberProduct.fst p.left p.left) p.left).hom ≫
      δ ◁ (twoFibreProductComm p.left p.left).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd p.left p.left) p.left).inv ≫ eB.hom ▷ p.left)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left) :
    let a := t ≫ TauCeti.Stack.twoFiberProduct.fst p.left p.left
    let b := t ≫ TauCeti.Stack.twoFiberProduct.snd p.left p.left
    ∃ (R : SpaceRep δ t) (S : SpaceRep a b) (i : R.space ⟶ S.isomSpace),
      IsAlgebraicSpace S.isomSpace ∧ MorphismProperty.presheaf @IsClosedImmersion i ∧
        i ≫ S.isomToBase = R.toBase := by
  obtain ⟨R, S, U, m, s, i, hS, hm, hs, hpb⟩ :=
    relativeDiagonalTest_isomPullback hX hY.1 p.left δ eA eB hcompat T t
  let c := (t.app (.mk (op T))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  have hbase : Y.str ((p.left.app (.mk (op T))).toFunctor.obj c.fst) =
      Y.str ((p.left.app (.mk (op T))).toFunctor.obj c.snd) :=
    hom_eq (yoneda.obj B) ((Y.toBase.app (.mk (op T))).toFunctor.map c.iso.hom)
  have hsep := ((isProperHom_iff _).mp (hY.2 T _ _ hbase U)).1
  let P := MorphismProperty.presheaf (@IsClosedImmersion.{u})
  letI : P.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @IsClosedImmersion
  letI : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hgraph := P.of_isPullback (pullback_lift_diagonal_isPullback s U.isomToBase) hsep
  have : IsIso (s ≫ U.isomToBase) := by
    rw [hs]
    infer_instance
  have hsection : P s := by
    rw [← pullback.lift_snd (𝟙 _) s (Category.id_comp (s ≫ U.isomToBase)),
      P.cancel_right_of_respectsIso]
    exact hgraph
  refine ⟨R, S, i, hS, P.of_isPullback hpb.flip hsection, ?_⟩
  exact (congrArg (i ≫ ·) hm.symm).trans
    ((Category.assoc i m U.isomToBase).symm.trans
      ((congrArg (· ≫ U.isomToBase) hpb.w).trans
        ((Category.assoc R.toBase s U.isomToBase).trans
          ((congrArg (R.toBase ≫ ·) hs).trans (Category.comp_id _)))))

end HodgeAtoms.Stack
