module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.api.genericStabilizerOrder_eq_choose
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The normalization source and the algebraic-space target have trivial generic
stabilizers: `D` lies in the normalization of an algebraic-space substack, and
`V₀` lies in an algebraic space. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.basis_weight.stabilizer_one"]
theorem genericFibre_basisWeight_stabilizer_one {K : Type u} [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (D : IntegralClosedSubstack νM₁.source)
    (V₀ : IntegralClosedSubstack (StackOver.ofAlgSpace M₂)) :
    genericStabilizerOrder νM₁.source D = 1 ∧
      genericStabilizerOrder (StackOver.ofAlgSpace M₂) V₀ = 1 := by
  have key : ∀ {X : StackOver (Spec (.of K))} (W : IntegralClosedSubstack X),
      (∀ (L : Type u) [Field L] [IsAlgClosed L]
        (x : W.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩),
        Subsingleton (Aut x)) →
      genericStabilizerOrder X W = 1 := by
    intro X W hAut
    have hspec := genericStabilizerOrder_existsUnique X W
    obtain ⟨n, hpred, hunique⟩ := hspec
    rcases hpred with ⟨U, i, f, himm, hcompat, hdense, hcard⟩
    have hpOne :
        ∃ (U : StackOver (Spec (.of K)))
          (i : StackOver.Hom U (W.W.toStackOver X))
          (f : dmFiniteTypeProperStacks.points U.X → dmFiniteTypeProperStacks.points W.W.toStack),
          dmStackOpenImmersion (W.W.toStackOver X) U i ∧
            (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) U.X) (s : T),
              f (dmFiniteTypeProperStacks.pointOfScheme U.X T t s) =
                dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                  (Pseudofunctor.StrongTrans.vcomp t i.left) s) ∧
            @DenseRange (dmFiniteTypeProperStacks.points W.W.toStack)
              (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
              (dmFiniteTypeProperStacks.points U.X) f ∧
            ∀ (L : Type u) [Field L] [IsAlgClosed L]
              (x : U.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩),
              Finite (Aut ((i.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x)) ∧
                Nat.card (Aut ((i.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x)) = 1 := by
      refine ⟨U, i, f, himm, hcompat, hdense, ?_⟩
      intro L hL hAlg x
      let y := (i.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x
      have hAuto : Subsingleton (Aut y) := hAut L y
      refine ⟨(hcard L x).1, ?_⟩
      exact (Nat.card_eq_one_iff_unique).2 ⟨hAuto, inferInstance⟩
    have hOne : n = 1 := (hunique 1 hpOne).symm
    have horder : genericStabilizerOrder X W = n := by
      rw [genericStabilizerOrder_eq_choose X W]
      exact hunique _ (Classical.choose_spec (genericStabilizerOrder_existsUnique X W).exists)
    exact horder.trans hOne
  have hAut₂ : ∀ (L : Type u) [Field L] [IsAlgClosed L]
      (x : V₀.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩),
      Subsingleton (Aut x) := by
    intro L _ _ x
    constructor
    intro a b
    apply Aut.ext
    apply Iso.ext
    apply ObjectProperty.hom_ext
    exact Discrete.hom_eq (X := _) (Y := _)
  have hAut₁ : ∀ (L : Type u) [Field L] [IsAlgClosed L]
      (x : D.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩),
      Subsingleton (Aut x) := by
    intro L _ _ x
    have hfaith_gen : ∀ {A B : SchPseudofunctor.{u}} {f : A.StrongTrans B}
        {P : BaseHomProperty.{u}} (hf : IsRepresentableWith P f) (b : Scheme.{u}ᵒᵖ)
        {a a' : A.obj ⟨b⟩} (α α' : a ⟶ a'),
        (f.app ⟨b⟩).toFunctor.map α = (f.app ⟨b⟩).toFunctor.map α' → α = α' := by
      intro A B f P hf b a a' α α' h
      obtain ⟨hA, -, hrep⟩ := hf
      have : IsGroupoid (A.obj ⟨b⟩) := hA b.unop
      have : IsIso α := IsGroupoid.all_isIso α
      obtain ⟨S, -⟩ := hrep b.unop (pointTrans B b.unop ((f.app ⟨b⟩).toFunctor.obj a'))
      let w := pointTrans B b.unop ((f.app ⟨b⟩).toFunctor.obj a')
      let p₀ : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩ :=
        (show ULift.{u + 1} (Discrete (b.unop ⟶ b.unop)) from ⟨⟨𝟙 _⟩⟩)
      let e : (f.app ⟨b⟩).toFunctor.obj a' ≅ (w.app ⟨b⟩).toFunctor.obj p₀ :=
        ((Cat.Hom.toNatIso (B.mapId ⟨b⟩)).app _).symm
      let d' : CategoryTheory.Limits.CategoricalPullback
          (f.app ⟨b⟩).toFunctor (w.app ⟨b⟩).toFunctor := ⟨a', p₀, e⟩
      let d₀ : CategoryTheory.Limits.CategoricalPullback
          (f.app ⟨b⟩).toFunctor (w.app ⟨b⟩).toFunctor :=
        ⟨a, p₀, (f.app ⟨b⟩).toFunctor.mapIso (asIso α) ≪≫ e⟩
      have hid : (w.app ⟨b⟩).toFunctor.map (𝟙 p₀) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      let m : d₀ ⟶ d' := ⟨α, 𝟙 p₀, (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hid.symm)⟩
      let m' : d₀ ⟶ d' := ⟨α', 𝟙 p₀, (congrArg (· ≫ e.hom) h.symm).trans
        ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hid.symm))⟩
      exact congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst
        ((S.subsingleton_hom b d₀ d').elim m m')
    have hfaith : ∀ {a a' : νM₁.source.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩}
        (α α' : a ⟶ a'),
        (νM₁.nu.left.app ⟨op (Spec (.of L))⟩).toFunctor.map α =
          (νM₁.nu.left.app ⟨op (Spec (.of L))⟩).toFunctor.map α' → α = α' :=
      fun α α' h => hfaith_gen νM₁.finite _ α α' h
    constructor
    intro a b
    apply Aut.ext
    apply Iso.ext
    apply ObjectProperty.hom_ext
    apply hfaith
    apply ObjectProperty.hom_ext
    exact Discrete.hom_eq (X := _) (Y := _)
  exact ⟨key D hAut₁, key V₀ hAut₂⟩

end HodgeAtoms.Stack
