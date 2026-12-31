module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.LinearAlgebra.HodgeStructure
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Countable
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

open AlgebraicGeometry
open scoped TensorProduct ContDiff Manifold

namespace HodgeAtoms

/-- A `ℂ`-linear identification of `ℂ ⊗[ℚ] V` with `H` that intertwines conjugations carries an
internal decomposition of `H` in weight `n`, exchanged by conjugation, to a pure Hodge structure
on `V`. -/
theorem existsPure_of_isInternal {V H : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup H]
    [Module ℂ H] (n : ℕ) (β : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] H) (c : H →ₛₗ[starRingEnd ℂ] H)
    (hc : ∀ t, c (β t) = β (HodgeStructure.conjugate V t))
    (W : ℕ → ℕ → Submodule ℂ H)
    (hoff : ∀ a b, a + b ≠ n → W a b = ⊥)
    (hint : DirectSum.IsInternal (fun i : ↥(Finset.antidiagonal n) => W i.1.1 i.1.2))
    (hconj : ∀ a b, (W a b).map c = W b a) :
    ∃ P : HodgeStructure.Pure V n, ∀ a b, P.piece a b = (W a b).comap β.toLinearMap := by
  have hcc : ∀ y, c (c y) = y := fun y => by
    obtain ⟨t, rfl⟩ := β.surjective y
    rw [hc, hc, HodgeStructure.conjugate_conjugate]
  have hmem : ∀ a b y, c y ∈ W a b ↔ y ∈ W b a := fun a b y => by
    constructor
    · intro h
      have : c (c y) ∈ W b a := by
        rw [← hconj a b]
        exact Submodule.mem_map_of_mem h
      rwa [hcc] at this
    · intro h
      rw [← hconj b a]
      exact Submodule.mem_map_of_mem h
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint
  let W' : ℕ × ℕ → Submodule ℂ H := fun i => W i.1 i.2
  have hne : ∀ i : {i // W' i ≠ ⊥}, i.1 ∈ Finset.antidiagonal n := fun i => by
    rw [Finset.mem_antidiagonal]
    by_contra h
    exact i.2 (hoff _ _ h)
  have hind : iSupIndep W' := by
    rw [← iSupIndep_ne_bot]
    exact hint.1.comp (f := fun i : {i // W' i ≠ ⊥} => ⟨i.1, hne i⟩)
      (fun a b h => Subtype.ext (congrArg (fun x => x.1) h))
  have htop : iSup W' = ⊤ :=
    top_le_iff.mp (hint.2 ▸ iSup_le fun i => le_iSup W' i.1)
  let o : Submodule ℂ H ≃o Submodule ℂ (ℂ ⊗[ℚ] V) := (Submodule.orderIsoMapComap β).symm
  refine ⟨{ piece := fun a b => (W a b).comap β.toLinearMap
            piece_eq_bot_of_add_ne := fun a b h => by
              rw [hoff a b h, Submodule.comap_bot]
              exact LinearEquiv.ker β
            isInternal := ?_
            conjugate_mem_iff := fun a b x => ?_ }, fun _ _ => rfl⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨(iSupIndep_map_orderIso_iff o).mpr hind, ?_⟩
    have := o.map_iSup W'
    rw [htop, o.map_top] at this
    exact this.symm
  · change β _ ∈ W a b ↔ β x ∈ W b a
    rw [← hc, hmem]




end HodgeAtoms
