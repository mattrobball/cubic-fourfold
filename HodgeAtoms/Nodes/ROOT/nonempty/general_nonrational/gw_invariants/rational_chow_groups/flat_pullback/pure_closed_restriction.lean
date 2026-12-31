module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_height
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.ClosedImmersionBaseChangeStalkDiagram
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u

/-- Pure relative dimension under closed restriction with maximality transfer: if
`φ : W ⟶ T` has pure relative dimension `n`, `i : A ⟶ W` is a closed immersion, and every
point of `W` generizing a point of the form `i a` with `a` maximal in its `i ≫ φ`-fibre
lies in the range of `i`, then `i ≫ φ` has pure relative dimension `n`. -/
theorem pureRelativeDimension_closedRestriction {A W T : Scheme.{u}} (i : A ⟶ W) (φ : W ⟶ T)
    (n : ℕ) [IsClosedImmersion i] [PureRelativeDimension n φ]
    (hmax : ∀ a : A, (∀ a' : A, (i ≫ φ) a' = (i ≫ φ) a → a' ⤳ a → a' = a) →
      ∀ w : W, φ w = φ (i a) → w ⤳ i a → w ∈ Set.range i) :
    PureRelativeDimension n (i ≫ φ) := by
  have generic_minimal : ∀ {X : Scheme.{u}} {Z : Set X}
      (hZ : Z ∈ irreducibleComponents X) (x : X),
      IsGenericPoint x Z → ∀ x' : X, x' ⤳ x → x' = x := by
    intro X Z hZ x hx x' hx'
    have hsub : Z ⊆ closure ({x'} : Set X) := by
      rw [← hx]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx'.mem_closure) isClosed_closure
    have heq : closure ({x'} : Set X) = Z :=
      (hZ.eq_of_le isIrreducible_singleton.closure hsub).symm
    have hx'_gen : IsGenericPoint x' Z := heq
    exact hx'_gen.eq hx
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
  have hle : RelativeDimensionLE n (i ≫ φ) := by
    refine ⟨fun t => ?_⟩
    haveI := hfiber_closed t
    rw [TauCeti.topologicalKrullDim_eq_iSup_height]
    refine iSup_le fun p => ?_
    have h1 : (Order.height p : WithBot ℕ∞) =
        (Order.height (Stacks.Flatness.fiberHom i φ t p) : WithBot ℕ∞) := by
      rw [Scheme.Hom.height_apply_eq_height]
    rw [h1]
    exact (TauCeti.height_le_topologicalKrullDim _).trans
      (RelativeDimensionLE.topologicalKrullDim_fiber_le (f := φ) t)
  refine (pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber
    (i ≫ φ)).mpr ⟨hle, fun t => ?_⟩
  rw [isPureDimensional_iff]
  intro Z hZ
  have hZ_closed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  let ξ : (i ≫ φ).fiber t := hZ.1.genericPoint
  have hξ_gen : IsGenericPoint ξ Z := hZ.1.isGenericPoint_genericPoint hZ_closed
  have hξmin : ∀ x' : (i ≫ φ).fiber t, x' ⤳ ξ → x' = ξ := generic_minimal hZ ξ hξ_gen
  obtain ⟨a, ha⟩ : ∃ a : A, (i ≫ φ).fiberι t ξ = a := ⟨_, rfl⟩
  have haψ : (i ≫ φ) a = t := by
    rw [← ha]
    exact ((i ≫ φ).fiberHomeo t ξ).property
  subst haψ
  have hξeq : ξ = (i ≫ φ).asFiber a := by
    apply ((i ≫ φ).fiberι _).isEmbedding.injective
    rw [Scheme.Hom.fiberι_asFiber]
    exact ha
  have hamin : ∀ a' : A, (i ≫ φ) a' = (i ≫ φ) a → a' ⤳ a → a' = a := by
    intro a' ha' hspec
    let p' : (i ≫ φ).fiber ((i ≫ φ) a) :=
      ((i ≫ φ).fiberHomeo _).symm ⟨a', ha'⟩
    have hp' : (i ≫ φ).fiberι _ p' = a' :=
      Scheme.Hom.fiberι_fiberHomeo_symm _ _ _
    have hspec' : p' ⤳ ξ := by
      apply ((i ≫ φ).fiberι _).isEmbedding.isInducing.specializes_iff.mp
      rw [hp', ha]
      exact hspec
    have heq := hξmin p' hspec'
    have h2 := congrArg ((i ≫ φ).fiberι _) heq
    rw [hp', ha] at h2
    exact h2
  have hiamin : ∀ w : W, φ w = φ (i a) → w ⤳ i a → w = i a := by
    intro w hwφ hspec
    obtain ⟨a', rfl⟩ := hmax a hamin w hwφ hspec
    have hspec' : a' ⤳ a :=
      IsClosedImmersion.isClosedEmbedding i |>.isInducing.specializes_iff.mp hspec
    have hψ : (i ≫ φ) a' = (i ≫ φ) a := by
      simp [Scheme.Hom.comp_apply, hwφ]
    rw [hamin a' hψ hspec']
  haveI := hfiber_closed ((i ≫ φ) a)
  have hheight : Order.height ξ = (n : ℕ∞) := by
    have hφ := HodgeAtoms.Chow.height_asFiber_eq_of_maximal φ n (i a) (by
      intro w hw hspec
      exact hiamin w (by simpa [Scheme.Hom.comp_apply] using hw) hspec)
    have h2 : Order.height ((i ≫ φ).asFiber a) =
        Order.height (Stacks.Flatness.fiberHom i φ ((i ≫ φ) a) ((i ≫ φ).asFiber a)) :=
      (Scheme.Hom.height_apply_eq_height _ _).symm
    rw [hξeq, h2, hfiber_asFiber a]
    exact hφ
  have hdimZ : topologicalKrullDim Z = (Order.height ξ : WithBot ℕ∞) := by
    rw [← hξ_gen]
    exact (TauCeti.height_eq_topologicalKrullDim_closure_singleton ξ).symm
  rw [hdimZ, hheight]
  norm_cast

end HodgeAtoms.Stack
