module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Constructible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.lift_set_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.fibre_count_well_defined
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.fibre_count_sublevel
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Geometric fibre counts of a finite unramified morphism

For a finite, formally unramified morphism `p : I ⟶ T` locally of finite presentation, the number
of geometric points of `I` over a geometric point of `T` depends only on the image point, and its
sublevel sets are open and retrocompact.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a finite, formally unramified morphism of schemes `p : I ⟶ T` locally of finite
presentation there is `d : T → ℕ` such that for every algebraically closed field `K` and every
`g : Spec K ⟶ T` the set of lifts `σ : Spec K ⟶ I` with `σ ≫ p = g` is finite with `d s` elements,
`s` the image point of `g`, and every sublevel set `{s | d s ≤ n}` is open and retrocompact. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.geometric_fibre_count"]
theorem exists_geometricFibreCount {I T : Scheme.{u}} (p : I ⟶ T) [IsFinite p]
    [FormallyUnramified p] [LocallyOfFinitePresentation p] :
    ∃ d : T → ℕ,
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
        Finite {σ : Spec (.of K) ⟶ I // σ ≫ p = g} ∧
          Nat.card {σ : Spec (.of K) ⟶ I // σ ≫ p = g} = d (g default)) ∧
      ∀ n : ℕ, IsOpen {s : T | d s ≤ n} ∧ IsRetrocompact {s : T | d s ≤ n} := by
  classical
  -- the count at `s`:geometric points over an algebraic closure of the residue field of `s`
  let d : T → ℕ := fun s => Nat.card {σ : Spec (.of (AlgebraicClosure (T.residueField s))) ⟶ I //
      σ ≫ p = Spec.map (CommRingCat.ofHom
        (algebraMap (T.residueField s) (AlgebraicClosure (T.residueField s)))) ≫
        T.fromSpecResidueField s}
  have h₁ : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
      Finite {σ : Spec (.of K) ⟶ I // σ ≫ p = g} ∧
        Nat.card {σ : Spec (.of K) ⟶ I // σ ≫ p = g} = d (g default) := by
    intro K _ _ g
    refine ⟨lift_set_finite p K g, ?_⟩
    have hpt : g default =
        (Spec.map (CommRingCat.ofHom
          (algebraMap (T.residueField (g default))
            (AlgebraicClosure (T.residueField (g default))))) ≫
          T.fromSpecResidueField (g default)) default :=
      (Scheme.fromSpecResidueField_apply (g default) _).symm
    obtain ⟨e⟩ := fibre_count_well_defined p K _ g _ hpt
    exact Nat.card_congr e
  exact ⟨d, h₁, fibre_count_sublevel p d h₁⟩

end HodgeAtoms.Stack.IntegralSubstack
