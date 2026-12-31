module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder_existsUnique
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization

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

/-- Every integral closed substack `W` of a stack `X` over `B` that is Deligne–Mumford, separated
and of finite type over `B` has a dense open substack `U` on which the automorphism groups of its
geometric points (objects over `Spec K`, `K` algebraically closed) are finite and have one common
cardinality, and that cardinality is unique. An open immersion identifies the automorphism groups
of corresponding points, and two dense opens of an integral stack have dense intersection. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.generic_stabilizer_order_spec_exists"]
theorem genericStabilizerOrder_spec_exists {B : Scheme.{u}} (X : StackOver B)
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
            Finite (Aut x) ∧ Nat.card (Aut x) = n := by
  have equivAut : ∀ {U : StackOver B} {i : StackOver.Hom U (W.W.toStackOver X)}
      (himm : dmStackOpenImmersion (W.W.toStackOver X) U i)
      (K : Type u) [Field K] [IsAlgClosed K]
      (x : U.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      Nonempty (Aut x ≃ Aut ((i.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x)) := by
    intro U i himm K _ _ x
    have hrep := himm.representable
    have hrep2 : IsRepresentableWith
        (fun Y T (r : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p) i.left := by
      obtain ⟨hF, hG, hdata⟩ :=
        (isRepresentableWith_iff i.left).mp ((representableOpenImmersion_iff i.left).mp hrep)
      refine (isRepresentableWith_iff i.left).mpr ⟨hF, hG, fun T t => ?_⟩
      obtain ⟨R, Z, e, hopen⟩ := hdata T t
      exact ⟨R, Z, e.symm, yoneda.preimage (e.inv ≫ R.toBase),
        (yoneda.map_preimage _).symm, hopen⟩
    have hstab : IsStabilizerPreserving i.left :=
      isStabilizerPreserving_of_isRepresentableOpenImmersion hrep2
    have hbij := (isStabilizerPreserving_iff i.left).mp hstab (Spec (.of K)) x
    refine ⟨Equiv.ofBijective
      (fun α : Aut x => Aut.of ((i.left.app ⟨op (Spec (.of K))⟩).toFunctor.mapIso α.asIso))
      ⟨?_, ?_⟩⟩
    · intro α β h
      have hhom : (i.left.app ⟨op (Spec (.of K))⟩).toFunctor.map α.asIso.hom =
          (i.left.app ⟨op (Spec (.of K))⟩).toFunctor.map β.asIso.hom :=
        congrArg
          (fun γ : Aut ((i.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) => γ.asIso.hom) h
      apply Aut.ext
      apply Iso.ext
      exact hbij.1 hhom
    · intro β
      obtain ⟨γ, hγ⟩ := hbij.2 β.asIso.hom
      obtain ⟨w, hw1, hw2⟩ := ((U.X.isGroupoid (Spec (.of K))).all_isIso γ).out
      refine ⟨Aut.of ⟨γ, w, hw1, hw2⟩, ?_⟩
      apply Aut.ext
      apply Iso.ext
      show (i.left.app ⟨op (Spec (.of K))⟩).toFunctor.map γ = β.asIso.hom
      exact hγ
  obtain ⟨n, hn, huniq⟩ := genericStabilizerOrder_existsUnique X W
  obtain ⟨U, i, f, himm, hcompat, hdense, hW⟩ := hn
  refine ⟨n, ⟨U, i, f, himm, hcompat, hdense, ?_⟩, ?_⟩
  · intro K _ _ x
    obtain ⟨e⟩ := equivAut himm K x
    obtain ⟨hfin, hcard⟩ := hW K x
    have := hfin
    exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e]; exact hcard⟩
  · intro n' hn'
    obtain ⟨U', i', f', himm', hcompat', hdense', hU'⟩ := hn'
    apply huniq
    refine ⟨U', i', f', himm', hcompat', hdense', ?_⟩
    intro K _ _ x
    obtain ⟨e⟩ := equivAut himm' K x
    obtain ⟨hfin, hcard⟩ := hU' K x
    have := hfin
    exact ⟨Finite.of_equiv _ e, by rw [← Nat.card_congr e]; exact hcard⟩



/-- The generic stabilizer order is the unique `n` of `genericStabilizerOrder_existsUnique`. -/
example {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X) :
    genericStabilizerOrder X W =
      Classical.choose (genericStabilizerOrder_existsUnique X W).exists :=
  (genericStabilizerOrder_existsUnique X W).unique
    (Classical.epsilon_spec (genericStabilizerOrder_existsUnique X W).exists)
    (Classical.choose_spec (genericStabilizerOrder_existsUnique X W).exists)

end HodgeAtoms.Stack.IntegralSubstack
