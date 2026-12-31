module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped BigOperators

namespace HodgeAtoms

/-- For a smooth connected projective complex surface, Euler characteristic is additive
along every short exact sequence of coherent modules when the cohomology groups are
finite-dimensional and vanish above degree two. The Euler characteristic is the
alternating sum of the dimensions in degrees zero, one, and two. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.twisted_structure_sequence_euler.surface_coherent_euler_additive.euler_additivity_from_cohomology_long_exact_sequence"]
theorem euler_additivity_from_cohomology_long_exact_sequence
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (C : ShortComplex S.scheme.Modules) (hC : C.ShortExact)
    (_hF : SheafOfModules.IsCoherent C.X₁) (_hE : SheafOfModules.IsCoherent C.X₂)
    (_hG : SheafOfModules.IsCoherent C.X₃)
    (hFdim : ∀ q : ℕ, letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩; FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₁ q))
    (hFvan : ∀ q : ℕ, letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩; 2 < q → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₁ q))
    (hEdim : ∀ q : ℕ, letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩; FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₂ q))
    (_hEvan : ∀ q : ℕ, letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩; 2 < q → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₂ q))
    (_hGdim : ∀ q : ℕ, letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩; FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₃ q))
    (_hGvan : ∀ q : ℕ, letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩; 2 < q → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₃ q)) :
    letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩
    (∑ q ∈ Finset.range 3,
      (-1 : ℤ) ^ q * (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₂ q) : ℤ)) =
      (∑ q ∈ Finset.range 3,
        (-1 : ℤ) ^ q * (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₁ q) : ℤ)) +
      (∑ q ∈ Finset.range 3,
        (-1 : ℤ) ^ q * (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₃ q) : ℤ)) := by
  let hOver : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩
  have hfd₁ (i : ℕ) : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₁ i) := hFdim i
  have hfd₂ (i : ℕ) : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₂ i) := hEdim i
  have hfd₃ (i : ℕ) : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology C.X₃ i) := _hGdim i
  have hadd := @Scheme.Modules.eulerCharBelow_eq_add ℂ _ S.scheme hOver C hC 3
    (fun i _ hi => hfd₁ i)
    (fun i _ => hfd₂ i)
    (hFvan 3 (by omega))
  have hsum (M : S.scheme.Modules) :
      @Scheme.Modules.eulerCharBelow ℂ _ S.scheme hOver M 3 =
        ∑ q ∈ Finset.range 3,
          (-1 : ℤ) ^ q *
            (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M q) : ℤ) := by
    simp only [AlgebraicGeometry.Scheme.Modules.eulerCharBelow_succ,
      AlgebraicGeometry.Scheme.Modules.eulerCharBelow_zero, Finset.sum_range_succ,
      Finset.sum_range_zero]
  rw [← hsum C.X₂, ← hsum C.X₁, ← hsum C.X₃]
  exact hadd

end HodgeAtoms
