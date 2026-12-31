module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.api.genericStabilizerOrder_eq_choose
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder_existsUnique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_functor_iso_of_vcomp_incl_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_postcompose_equiv

/-! # Generic stabilizer order is invariant under an equivalence of integral closed substacks -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Generic stabilizer order is invariant under a fibrewise equivalence of
integral closed substacks with quasi-inverse `s`: transport the defining
dense open of `V` along `r` and use uniqueness. -/
@[blueprint "generic_stabilizer_order_eq_of_equiv"]
theorem genericStabilizerOrder_eq_of_equiv {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (r : StackOver.Hom (V.W.toStackOver Y) (Z.W.toStackOver X))
    (s : StackOver.Hom (Z.W.toStackOver X) (V.W.toStackOver Y))
    (hrEquiv : r.left.IsFiberwiseEquiv) (hsEquiv : s.left.IsFiberwiseEquiv)
    (hA2 : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((s.left.vcomp r.left).vcomp (Z.W.inclusionOver X).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (Z.W.inclusionOver X).left))) :
    genericStabilizerOrder X Z = genericStabilizerOrder Y V := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  have hnV : ∃ (U : StackOver (Spec (CommRingCat.of K)))
      (i : StackOver.Hom U (V.W.toStackOver Y))
      (f : dmFiniteTypeProperStacks.points U.X → dmFiniteTypeProperStacks.points V.W.toStack),
      dmStackOpenImmersion (V.W.toStackOver Y) U i ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) U.X) (s : T),
          f (dmFiniteTypeProperStacks.pointOfScheme U.X T t s) =
            dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp t i.left) s) ∧
        @DenseRange (dmFiniteTypeProperStacks.points V.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          (dmFiniteTypeProperStacks.points U.X) f ∧
        ∀ (K' : Type u) [Field K'] [IsAlgClosed K']
          (x : U.X.toSchPseudofunctor.obj ⟨op (Spec (.of K'))⟩),
          Finite (Aut ((i.left.app ⟨op (Spec (.of K'))⟩).toFunctor.obj x)) ∧
            Nat.card (Aut ((i.left.app ⟨op (Spec (.of K'))⟩).toFunctor.obj x)) =
              genericStabilizerOrder Y V := by
    rw [genericStabilizerOrder_eq_choose]
    exact Classical.choose_spec (genericStabilizerOrder_existsUnique Y V).exists
  obtain ⟨U, i, f, himm, hcompat, hdenseU, hconst⟩ := hnV
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points U.X) :=
    dmFiniteTypeProperStacks.pointsTopology U.X
  obtain ⟨rbar, hrbar_cont, hrbar_mk⟩ := exists_continuous_points_map_mk r.left
  obtain ⟨sbar, hsbar_cont, hsbar_mk⟩ := exists_continuous_points_map_mk s.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (V.W.toStackOver Y).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (V.W.toStackOver Y).toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (Z.W.toStackOver X).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (Z.W.toStackOver X).toOver.left
  have hpt_r : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.W.toStack)
      (s : T),
      rbar (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T (t.vcomp r.left) s := by
    intro T t s
    have h1 := hrbar_mk ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (V.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
        ((t.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)⟩
    refine h1.trans ?_
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
        (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
      (Cat.Hom.toNatIso (r.left.naturality
        (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
      ((Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
        (.mk (op (Spec (T.residueField s)))))).symm.app _)
  have hrbar_surj : Function.Surjective rbar := by
    intro z
    induction z using Quot.ind with
    | mk b =>
      refine ⟨sbar (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩), ?_⟩
      rw [hsbar_mk b, hrbar_mk ⟨b.S, b.isSpecOfField,
        (s.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩]
      obtain ⟨η⟩ := nonempty_functorIso_of_vcomp_incl_iso Z.W hA2 b.S
      refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app _ ≪≫
        (η.app b.x) ≪≫
        ((Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app _).symm
  let ir : StackOver.Hom U (Z.W.toStackOver X) :=
    Over.homMk (i.left ≫ r.left) (by rw [Category.assoc, Over.w r, Over.w i])
  have himm' : dmStackOpenImmersion (Z.W.toStackOver X) U ir := by
    refine ⟨(closedSubstack_inherits_stack_properties X Z).1, himm.2.1,
      (closedSubstack_inherits_stack_properties X Z).2.1, himm.2.2.2.1,
      (closedSubstack_inherits_stack_properties X Z).2.2, himm.2.2.2.2.2.1, ?_⟩
    exact representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right i.left
      himm.2.2.2.2.2.2 r.left hrEquiv
  have hcompat' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) U.X) (s : T),
      (rbar ∘ f) (dmFiniteTypeProperStacks.pointOfScheme U.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t ir.left) s := by
    intro T t s
    show rbar (f (dmFiniteTypeProperStacks.pointOfScheme U.X T t s)) = _
    rw [hcompat T t s, hpt_r T (t.vcomp i.left) s]
    rfl
  have hdense' : @DenseRange (dmFiniteTypeProperStacks.points Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.points U.X) (rbar ∘ f) :=
    DenseRange.comp hrbar_surj.denseRange hdenseU hrbar_cont
  have hconst' : ∀ (K' : Type u) [Field K'] [IsAlgClosed K']
      (x : U.X.toSchPseudofunctor.obj ⟨op (Spec (.of K'))⟩),
      Finite (Aut ((ir.left.app ⟨op (Spec (.of K'))⟩).toFunctor.obj x)) ∧
        Nat.card (Aut ((ir.left.app ⟨op (Spec (.of K'))⟩).toFunctor.obj x)) =
          genericStabilizerOrder Y V := by
    intro K' _ _ x
    have h1 := hconst K' x
    haveI : (r.left.app ⟨op (Spec (.of K'))⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff r.left).mp hrEquiv _
    let eAut := (CategoryTheory.Equivalence.fullyFaithfulFunctor
      (r.left.app ⟨op (Spec (.of K'))⟩).toFunctor.asEquivalence).autMulEquivOfFullyFaithful
      ((i.left.app ⟨op (Spec (.of K'))⟩).toFunctor.obj x)
    exact ⟨(eAut.toEquiv.finite_iff).mp h1.1, (Nat.card_congr eAut.toEquiv).symm.trans h1.2⟩
  have hPZ : ∃ (U : StackOver (Spec (CommRingCat.of K)))
      (i : StackOver.Hom U (Z.W.toStackOver X))
      (f : dmFiniteTypeProperStacks.points U.X → dmFiniteTypeProperStacks.points Z.W.toStack),
      dmStackOpenImmersion (Z.W.toStackOver X) U i ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) U.X) (s : T),
          f (dmFiniteTypeProperStacks.pointOfScheme U.X T t s) =
            dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp t i.left) s) ∧
        @DenseRange (dmFiniteTypeProperStacks.points Z.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
          (dmFiniteTypeProperStacks.points U.X) f ∧
        ∀ (K' : Type u) [Field K'] [IsAlgClosed K']
          (x : U.X.toSchPseudofunctor.obj ⟨op (Spec (.of K'))⟩),
          Finite (Aut ((i.left.app ⟨op (Spec (.of K'))⟩).toFunctor.obj x)) ∧
            Nat.card (Aut ((i.left.app ⟨op (Spec (.of K'))⟩).toFunctor.obj x)) =
              genericStabilizerOrder Y V :=
    ⟨U, ir, rbar ∘ f, himm', hcompat', hdense', hconst'⟩
  have hspecZ := Classical.choose_spec (genericStabilizerOrder_existsUnique X Z).exists
  rw [genericStabilizerOrder_eq_choose]
  exact (genericStabilizerOrder_existsUnique X Z).unique hspecZ hPZ

end HodgeAtoms.Stack
