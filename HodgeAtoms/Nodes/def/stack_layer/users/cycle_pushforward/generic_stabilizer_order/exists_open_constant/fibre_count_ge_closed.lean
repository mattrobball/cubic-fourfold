module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Constructible
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.finite_nat_card_ge_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.fibre_count_ge_closed_diagonal_clopen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.geometric_lift_count_locus_closed

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For the geometric fibre count `d` of a finite, formally unramified morphism `p : I ⟶ T`
locally of finite presentation, every superlevel set `{s | m ≤ d s}` is closed: it is the image
of the open locus of pairwise distinct `m`-tuples in the `m`-fold fibre power of `p` over `T`,
and the fibre power map to `T` is finite, hence closed. -/
@[blueprint "fibre_count_ge_closed"]
theorem fibre_count_ge_closed {I T : Scheme.{u}} (p : I ⟶ T) [IsFinite p]
    [FormallyUnramified p] [LocallyOfFinitePresentation p] (d : T → ℕ)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
      Finite {σ : Spec (.of K) ⟶ I // σ ≫ p = g} ∧
        Nat.card {σ : Spec (.of K) ⟶ I // σ ≫ p = g} = d (g default)) :
    ∀ m : ℕ, IsClosed {s : T | m ≤ d s} := by
  classical
  intro m
  let geometricLocus : Set T := {s : T | ∃ K : Type u, ∃ hK : Field K,
    letI : Field K := hK
    ∃ hAlg : IsAlgClosed K,
      letI : IsAlgClosed K := hAlg
      ∃ g : Spec (.of K) ⟶ T, g default = s ∧
        Nonempty (Fin m ↪ {σ : Spec (.of K) ⟶ I // σ ≫ p = g})}
  have hgeometric : IsClosed geometricLocus := by
    simpa [geometricLocus] using geometric_lift_count_locus_closed p
      (fibre_count_ge_closed_diagonal_clopen p) m
  have hEq : {s : T | m ≤ d s} = geometricLocus := by
    ext s
    constructor
    · intro hs
      let K := AlgebraicClosure (T.residueField s)
      letI : Field K := inferInstance
      letI : IsAlgClosed K := inferInstance
      let g : Spec (.of K) ⟶ T :=
        Spec.map (CommRingCat.ofHom (algebraMap (T.residueField s) K)) ≫
          T.fromSpecResidueField s
      have hg : g default = s := by
        change (T.fromSpecResidueField s)
          ((Spec.map (CommRingCat.ofHom (algebraMap (T.residueField s) K))).base default) = s
        exact Scheme.fromSpecResidueField_apply s _
      let A := {σ : Spec (.of K) ⟶ I // σ ≫ p = g}
      have hcount : Nat.card A = d s := by
        calc
          Nat.card A = Nat.card {σ : Spec (.of K) ⟶ I // σ ≫ p = g} := rfl
          _ = d (g default) := (hd K g).2
          _ = d s := congrArg d hg
      have hA : Finite A := (hd K g).1
      letI : Finite A := hA
      have hm : m ≤ Nat.card A := by simpa [hcount] using hs
      have he : Nonempty (Fin m ↪ A) :=
        (finite_nat_card_ge_embedding (A := A) m).mp hm
      exact ⟨K, inferInstance, inferInstance, g, hg, he⟩
    · rintro ⟨K, hK, hAlg, g, hg, ⟨e⟩⟩
      letI : Field K := hK
      letI : IsAlgClosed K := hAlg
      let A := {σ : Spec (.of K) ⟶ I // σ ≫ p = g}
      have h := hd K g
      have hA : Finite A := by simpa [A] using h.1
      letI : Finite A := hA
      have hle := (finite_nat_card_ge_embedding (A := A) m).mpr ⟨e⟩
      rw [show Nat.card A = d (g default) by simpa [A] using h.2, hg] at hle
      exact hle
  rw [hEq]
  exact hgeometric

end HodgeAtoms.Stack.IntegralSubstack
