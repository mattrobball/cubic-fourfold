module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# The generic stabilizer order of an integral closed substack

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`genericStabilizerOrder` and its two existence statements (stated there over `Spec ℂ` with the
`ℂ`-points of the open substack; here the geometric points: objects over `Spec K` for every
algebraically closed field `K`).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u


/-- Let `W` be an integral closed substack of a stack `X` over `B` that is Deligne–Mumford,
separated and of finite type over `B` (these hypotheses on `X` are fields of
`IntegralClosedSubstack`). There is exactly one natural number `n` such that some dense open
substack `U ⟶ W` (a `dmStackOpenImmersion` over `B` whose map on stack points has dense image) has
the property that for every algebraically closed field `K` and every object `x` of `U` over
`Spec K`, with image `w = i(x)` in `W`, the automorphism group `Aut_W(w)` is finite of cardinality
`n`. Uniqueness is the independence of `n` from the choice of `U`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.part1"]
theorem genericStabilizerOrder_existsUnique {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) :
    ∃! n : ℕ,
      ∃ (U : StackOver B) (i : StackOver.Hom U (W.W.toStackOver X))
        (f : dmFiniteTypeProperStacks.points U.X → dmFiniteTypeProperStacks.points W.W.toStack),
        dmStackOpenImmersion (W.W.toStackOver X) U i ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) U.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme U.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (Pseudofunctor.StrongTrans.vcomp t i.left) s) ∧
          @DenseRange (dmFiniteTypeProperStacks.points W.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
            (dmFiniteTypeProperStacks.points U.X) f ∧
          ∀ (K : Type u) [Field K] [IsAlgClosed K]
            (x : U.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
            Finite (Aut ((i.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x)) ∧
              Nat.card (Aut ((i.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x)) = n := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  obtain ⟨n, O, hO, hne, hretro, hconst⟩ := exists_open_constant_stabilizer X W
  obtain ⟨U, i, f, himm, hcompat, hrange, hmem⟩ :=
    exists_openSubstack_of_isOpen X W.isSeparated W.isFiniteType W.isDeligneMumford W.W O hO hretro
  refine ⟨n, ⟨U, i, f, himm, hcompat, ?_, fun K _ _ x => hconst K _ (hmem K x)⟩, ?_⟩
  · change Dense (Set.range f)
    rw [hrange]
    exact hO.dense hne
  · rintro n' ⟨U', i', f', himm', hcompat', hdense', hn'⟩
    have hopen : IsOpen (Set.range f) :=
      representableOpenImmersion_points_range_isOpen i.left himm.2.2.2.2.2.2 f hcompat
    have hopen' : IsOpen (Set.range f') :=
      representableOpenImmersion_points_range_isOpen i'.left himm'.2.2.2.2.2.2 f' hcompat'
    have hne₁ : (Set.range f).Nonempty := by rw [hrange]; exact hne
    have hne₂ : (Set.range f').Nonempty :=
      haveI := hdense'.nonempty
      Set.range_nonempty f'
    obtain ⟨p, hp, hp'⟩ := (hopen.dense hne₁).inter_open_nonempty _ hopen' hne₂
    obtain ⟨⟨S, hS, y⟩, rfl⟩ := Quot.exists_rep p
    obtain ⟨k, hk, ⟨e⟩⟩ := id hS
    let : Field k := hk.toField
    let K : Type u := AlgebraicClosure k
    let g : Spec (.of K) ⟶ S :=
      Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ e.inv
    let w : W.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩ :=
      (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y
    have hclass : (show dmFiniteTypeProperStacks.points W.W.toStack from
        Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, w⟩) =
        Quot.mk _ ⟨S, hS, y⟩ :=
      Quot.sound ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, 𝟙 _, g,
        ⟨(Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (op (Spec (.of K)))))).app w⟩⟩
    obtain ⟨x, ⟨ex⟩⟩ := representableOpenImmersion_lift_field_point i.left himm.2.2.2.2.2.2 f
      hcompat K w (Set.mem_of_eq_of_mem hclass hp')
    obtain ⟨x', ⟨ex'⟩⟩ := representableOpenImmersion_lift_field_point i'.left himm'.2.2.2.2.2.2 f'
      hcompat' K w (Set.mem_of_eq_of_mem hclass hp)
    have h₁ := (hconst K _ (hmem K x)).2
    have h₂ := (hn' K x').2
    rw [← h₂, ← h₁]
    exact Nat.card_congr (Aut.autMulEquivOfIso (ex' ≪≫ ex.symm)).toEquiv



end HodgeAtoms.Stack.IntegralSubstack
