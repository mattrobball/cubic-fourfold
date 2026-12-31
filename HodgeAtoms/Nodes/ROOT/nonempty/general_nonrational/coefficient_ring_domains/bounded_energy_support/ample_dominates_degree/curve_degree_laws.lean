module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Curves.Degree.Power


@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- On an integral proper curve over a field, Euler degree is additive under tensor
products, scales by the exponent under natural tensor powers, and changes sign under
duality. Global generation implies nonnegative degree. A nonzero global section
also implies nonnegative degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree.curve_degree_laws"]
theorem ample_dominates_degree_curve_degree_laws
    {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k] :
    (∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C),
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k L +
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k M) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf C) (n : ℕ),
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k (TauCeti.tensorPow L n) =
        (n : ℤ) * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k L) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf C),
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L) =
        - TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k L) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf C),
      L.IsGloballyGenerated → 0 ≤ TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k L) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf C),
      (∃ s : Γ(L.obj, ⊤), s ≠ 0) → 0 ≤ TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k L) := by
  have hdim : topologicalKrullDim C ≤ (1 : ℕ) := by
    rw [AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one k]
    norm_num
  have hrel : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
      (C ↘ Spec (.of k)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field
      (d := 1) (C ↘ Spec (.of k))).2 hdim
  letI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
      (C ↘ Spec (.of k)) := hrel
  have h_tensor_add (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k L +
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k M := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M),
        ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k L,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k M,
        TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct]
    exact TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mul_of_isIntegral k
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk M)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L M
    exact h_tensor_add L M
  · intro L n
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k (TauCeti.tensorPow L n),
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pow_of_isIntegral,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk]
  · intro L
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L),
        ← TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk L,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk k L]
    exact TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_inv_of_isIntegral k
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)
  · intro L hL
    obtain ⟨x⟩ := AlgebraicGeometry.IsIntegral.nonempty (X := C)
    obtain ⟨s, hs⟩ :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff.mp hL) x
    have hs0 : s ≠ 0 := by
      intro hzero
      subst s
      simp [AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_zero] at hs
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_nonneg_of_ne_zero
      k L s hs0
  · intro L hL
    obtain ⟨s, hs⟩ := hL
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_nonneg_of_ne_zero
      k L s hs

end HodgeAtoms
