module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.ClosedImmersionBaseChangeStalkDiagram
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u

/-- If `φ : W ⟶ T` has pure relative dimension `n`, `i : A ⟶ W` is a closed immersion,
and the point of the scheme-theoretic fibre of `i ≫ φ` at `a` has height `n`, then every
point of `W` generizing `i a` in the same `φ`-fibre lies in the range of `i`. -/
@[blueprint "pure_dim_closed_height_generization"]
theorem closedHeightGenerization_mem_range {A W T : Scheme.{u}} (i : A ⟶ W) (φ : W ⟶ T)
    (n : ℕ) [IsClosedImmersion i] [PureRelativeDimension n φ] [LocallyOfFiniteType φ]
    (a : A) (hheight : Order.height ((i ≫ φ).asFiber a) = (n : ℕ∞))
    (w : W) (hwφ : φ w = φ (i a)) (hspec : w ⤳ i a) : w ∈ Set.range i := by
  -- The map of scheme-theoretic fibres induced by `i` is a closed immersion.
  have hfiber_closed : ∀ t : T, IsClosedImmersion (Stacks.Flatness.fiberHom i φ t) := by
    intro t
    exact Stacks.Cohomology.ClosedImmersionBaseChange.isClosedImmersion_of_isPullback
      (Stacks.Flatness.isPullback_fiberHom i φ t)
  have hfiber_asFiber : ∀ (a : A), Stacks.Flatness.fiberHom i φ ((i ≫ φ) a)
        ((i ≫ φ).asFiber a) = φ.asFiber (i a) := by
    intro a
    apply (φ.fiberι _).isEmbedding.injective
    have h2 := congrArg (fun u : (i ≫ φ).fiber ((i ≫ φ) a) ⟶ W =>
      u ((i ≫ φ).asFiber a)) (Stacks.Flatness.fiberHom_fiberι i φ ((i ≫ φ) a))
    simp only [Scheme.Hom.comp_apply, Scheme.Hom.fiberι_asFiber] at h2
    exact h2.trans (Scheme.Hom.fiberι_asFiber φ (i a)).symm
  have hheightφ : Order.height (φ.asFiber (i a)) = (n : ℕ∞) := by
    haveI := hfiber_closed ((i ≫ φ) a)
    have h2 : Order.height ((i ≫ φ).asFiber a) =
        Order.height (Stacks.Flatness.fiberHom i φ ((i ≫ φ) a) ((i ≫ φ).asFiber a)) :=
      (Scheme.Hom.height_apply_eq_height _ _).symm
    rw [hfiber_asFiber a] at h2
    exact h2.symm.trans hheight
  -- The point of `w` in the same scheme-theoretic fibre.
  let fw : φ.fiber (φ (i a)) := (φ.fiberHomeo _).symm ⟨w, hwφ⟩
  have hfwι : φ.fiberι (φ (i a)) fw = w :=
    Scheme.Hom.fiberι_fiberHomeo_symm _ _ _
  have hspecF : fw ⤳ φ.asFiber (i a) := by
    apply (φ.fiberι _).isEmbedding.isInducing.specializes_iff.mp
    rw [hfwι, Scheme.Hom.fiberι_asFiber]
    exact hspec
  have hle : (Order.height fw : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
    refine (TauCeti.height_le_topologicalKrullDim fw).trans ?_
    exact_mod_cast RelativeDimensionLE.topologicalKrullDim_fiber_le (f := φ) (φ (i a))
  by_cases hfw : fw = φ.asFiber (i a)
  · have hwa : w = i a := by
      have h1 := congrArg (φ.fiberι (φ (i a))) hfw
      rw [hfwι, Scheme.Hom.fiberι_asFiber] at h1
      exact h1
    exact ⟨a, hwa.symm⟩
  · exfalso
    have hlt : φ.asFiber (i a) < fw :=
      ⟨hspecF, fun h => hfw (Specializes.antisymm hspecF h).eq⟩
    have h1 : Order.height (φ.asFiber (i a)) + 1 ≤ Order.height fw := by
      rw [Order.height_eq_iSup_lt_height fw]
      exact le_iSup_of_le (φ.asFiber (i a)) (le_iSup_of_le hlt le_rfl)
    rw [hheightφ] at h1
    have h2 : ((n : ℕ∞) + 1 : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
      (WithBot.coe_le_coe.mpr h1).trans hle
    have h3 : (n : ℕ∞) + 1 ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp h2
    have hlt_n : (n : ℕ∞) < (n : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self n
    exact (not_le.mpr hlt_n) h3

end HodgeAtoms.Stack
