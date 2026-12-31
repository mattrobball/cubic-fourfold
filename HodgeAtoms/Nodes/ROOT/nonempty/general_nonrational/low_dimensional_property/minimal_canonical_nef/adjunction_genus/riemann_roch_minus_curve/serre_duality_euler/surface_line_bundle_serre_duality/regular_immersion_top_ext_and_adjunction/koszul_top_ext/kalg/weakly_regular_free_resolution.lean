module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.KoszulComplex.Regular
public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation
public import Mathlib.LinearAlgebra.Matrix.Dual
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation.api

public section

namespace HodgeAtoms

/-- A weakly regular sequence has an augmented Koszul complex resolving its quotient. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_free_resolution"]
theorem weakly_regular_free_resolution {A : Type*} [CommRing A] {c : ℕ}
    (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    (let I : Ideal A :=
      Ideal.ofList (List.ofFn f)
     (∀ n : ℕ,
      Module.Free A (ExteriorAlgebra.exteriorPower A n (Fin c → A)) ∧
        Module.Finite A (ExteriorAlgebra.exteriorPower A n (Fin c → A))) ∧
    (∀ n : ℕ, c < n → Subsingleton (ExteriorAlgebra.exteriorPower A n (Fin c → A))) ∧
    (∀ n : ℕ, 0 < n →
      (TauCeti.koszulComplex (dotProductEquiv A (Fin c) f)).ExactAt n) ∧
    (∃ e :
        (ExteriorAlgebra.exteriorPower A 0 (Fin c → A) ⧸
          LinearMap.range
            (TauCeti.koszulDifferential (dotProductEquiv A (Fin c) f) 0)) ≃ₗ[A]
          A ⧸ I,
      ∀ x : ExteriorAlgebra.exteriorPower A 0 (Fin c → A),
        e (Submodule.Quotient.mk x) =
          koszulDegreeZeroAugmentation A (Fin c → A)
            I x) ∧
    Function.Surjective
      (koszulDegreeZeroAugmentation A (Fin c → A)
        I) ∧
    LinearMap.ker
        (koszulDegreeZeroAugmentation A (Fin c → A) I) =
      LinearMap.range
        (TauCeti.koszulDifferential (dotProductEquiv A (Fin c) f) 0))
    := by
  classical
  dsimp only
  have hform : dotProductEquiv A (Fin c) f = Fintype.linearCombination A f := by
    apply LinearMap.ext
    intro v
    change dotProduct f v = _
    simp [dotProduct, Fintype.linearCombination_apply, mul_comm]
  have hmap :
      (LinearMap.range (TauCeti.koszulDifferential (dotProductEquiv A (Fin c) f) 0)).map
          (exteriorPower.zeroEquiv A (Fin c → A)).toLinearMap =
        (Ideal.ofList (List.ofFn f) : Submodule A A) := by
    rw [TauCeti.map_zeroEquiv_range_koszulDifferential_zero, hform,
      Fintype.range_linearCombination]
    change Ideal.span (Set.range f) = Ideal.span {r | r ∈ List.ofFn f}
    congr 1
    ext r
    exact (List.mem_ofFn' f r).symm
  have hzero : ∀ x : ExteriorAlgebra.exteriorPower A 0 (Fin c → A),
      exteriorPower.zeroEquiv A (Fin c → A) x = ExteriorAlgebra.algebraMapInv x.val := by
    intro x
    obtain ⟨a, rfl⟩ := (exteriorPower.zeroEquiv A (Fin c → A)).symm.surjective x
    simp [exteriorPower.zeroEquiv_symm_apply]
  let e := Submodule.Quotient.equiv _ _ _ hmap
  have he (x : ExteriorAlgebra.exteriorPower A 0 (Fin c → A)) :
      e (Submodule.Quotient.mk x) =
        koszulDegreeZeroAugmentation A (Fin c → A) (Ideal.ofList (List.ofFn f)) x := by
    change Ideal.Quotient.mk _ (exteriorPower.zeroEquiv A (Fin c → A) x) = _
    rw [hzero, koszulDegreeZeroAugmentation_def]
    rfl
  refine ⟨fun n => ⟨inferInstance, inferInstance⟩, ?_, ?_, ⟨e, he⟩, ?_, ?_⟩
  · intro n hn
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Module.subsingleton A _
    · have h := exteriorPower.eq_zero_of_finrank_lt (R := A) (M := Fin c → A) n
          (by simpa using hn)
      exact ⟨fun x y => (h x).trans (h y).symm⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [hform]
    exact TauCeti.koszulComplex.exactAt_of_isWeaklyRegular f hf k
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨x, (he x).symm⟩
  · ext x
    rw [LinearMap.mem_ker, ← he, map_eq_zero_iff _ e.injective, Submodule.Quotient.mk_eq_zero]

end HodgeAtoms
