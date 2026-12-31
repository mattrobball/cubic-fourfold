module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_main
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import Mathlib.Algebra.DirectSum.Module

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.Stack

universe u

/-- The twist formula after character localization: the cap with the top Chern class of
`V ⊗ L` is the sum over `j` of the `j`-th Chern cap of `V` composed with the `(d - j)`-th power
of the first Chern cap of `L`, for a bundle `V` of rank `d` and a line bundle `L` on the action
quotient. -/
theorem localizedEquivariantChernCap_tensor_line {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (V L : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (d : ℕ)
    (hV : ∀ (x : (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        X.stack X.action).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (V.pullback x).rank t = d)
    (hL : ∀ (x : (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        X.stack X.action).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1) :
    localizedEquivariantChernCap X (stackFiniteLocallyFree_tensor V L) d =
      ∑ j ∈ Finset.range (d + 1),
        localizedEquivariantChernCap X V j * (localizedEquivariantChernCap X L 1) ^ (d - j) := by
  apply LinearMap.ext
  intro z
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul coeff x =>
    simp only [localizedEquivariantChernCap_eq]
    rw [localizedEquivariantChowCap_tmul]
    have hring : (∑ j ∈ Finset.range (d + 1),
          localizedEquivariantChowCap X ⟨(equivariantChowChernClass X V j).val,
            equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩ *
          (localizedEquivariantChowCap X ⟨(equivariantChowChernClass X L 1).val,
            equivariantOperationalChowClass_mem_ring X (1 : ℤ)
              (equivariantChowChernClass X L 1)⟩) ^ (d - j)) =
        localizedEquivariantChowCap X (∑ j ∈ Finset.range (d + 1),
          ⟨(equivariantChowChernClass X V j).val,
            equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩ *
          ⟨(equivariantChowChernClass X L 1).val,
            equivariantOperationalChowClass_mem_ring X (1 : ℤ)
              (equivariantChowChernClass X L 1)⟩ ^ (d - j)) := by
      let opV : ℕ → equivariantOperationalChowRing X := fun j =>
        ⟨(equivariantChowChernClass X V j).val,
          equivariantOperationalChowClass_mem_ring X (j : ℤ)
            (equivariantChowChernClass X V j)⟩
      let opL : equivariantOperationalChowRing X :=
        ⟨(equivariantChowChernClass X L 1).val,
          equivariantOperationalChowClass_mem_ring X (1 : ℤ)
            (equivariantChowChernClass X L 1)⟩
      have hpow : ∀ (a : equivariantOperationalChowRing X) (n : ℕ),
          localizedEquivariantChowCap X (a ^ n) =
            (localizedEquivariantChowCap X a) ^ n := by
        intro a n
        induction n with
        | zero =>
            rw [pow_zero, pow_zero]
            exact localizedEquivariantChowCap_one X
        | succ n ih =>
            rw [pow_succ, pow_succ, localizedEquivariantChowCap_mul, ih]
      change (∑ j ∈ Finset.range (d + 1),
          localizedEquivariantChowCap X (opV j) *
            (localizedEquivariantChowCap X opL) ^ (d - j)) =
        localizedEquivariantChowCap X (∑ j ∈ Finset.range (d + 1),
          opV j * opL ^ (d - j))
      have hgen : ∀ s : Finset ℕ,
          (∑ j ∈ s, localizedEquivariantChowCap X (opV j) *
            (localizedEquivariantChowCap X opL) ^ (d - j)) =
          localizedEquivariantChowCap X (∑ j ∈ s, opV j * opL ^ (d - j)) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            rw [Finset.sum_empty, Finset.sum_empty,
              localizedEquivariantChowCap_zero]
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha, localizedEquivariantChowCap_add, ih,
              localizedEquivariantChowCap_mul, hpow]
      exact hgen (Finset.range (d + 1))
    rw [hring, localizedEquivariantChowCap_tmul]
    congr 1
    rw [equivariantOpCap_chernCap_tensor_line X V L d hV hL]
    rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_pow]
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

end HodgeAtoms.Stack
