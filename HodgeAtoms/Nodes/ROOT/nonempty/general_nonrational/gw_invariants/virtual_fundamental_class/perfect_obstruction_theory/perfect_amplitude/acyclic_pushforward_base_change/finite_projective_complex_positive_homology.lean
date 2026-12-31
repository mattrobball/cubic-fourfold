module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
import TauCeti.Algebra.Homology.ModuleCat.FiberVanishing

public section

open CategoryTheory Limits

namespace HodgeAtoms

universe u

/-- Under the hypotheses that every fibre has no positive cohomology, the original bounded
complex of finite projectives has no positive cohomology. -/
@[blueprint "finite_projective_complex_positive_homology"]
theorem finiteProjectiveComplexPositiveHomology {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℕ)
    (hLower : P.IsStrictlyGE 0) (hUpper : P.IsStrictlyLE (b : ℤ))
    (hTerms : ∀ j, Module.Finite R (P.X j) ∧ Module.Projective R (P.X j))
    (hFibres : ∀ (p : PrimeSpectrum R) (i : ℕ), 1 ≤ i →
      Subsingleton ((((ModuleCat.extendScalars.{u, u, u}
        (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex (.up ℤ)).obj
        P).homology (i : ℤ))) :
    ∀ i : ℕ, 1 ≤ i → Subsingleton (P.homology (i : ℤ)) := by
  have : P.IsStrictlyGE 0 := hLower
  have : P.IsStrictlyLE (b : ℤ) := hUpper
  intro n hn
  -- Above the amplitude the term itself is zero, so its homology vanishes.
  by_cases hAbove : (b : ℤ) < (n : ℤ)
  · have hX : IsZero (P.X (n : ℤ)) := P.isZero_of_isStrictlyLE (b : ℤ) (n : ℤ) hAbove
    exact ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.ExactAt.isZero_homology (HomologicalComplex.ExactAt.of_isZero hX))
  · -- In degrees `1` through `b` the term is finite and the next term is projective.
    -- Vanishing on every prime fibre gives vanishing on every maximal fibre.
    have : Module.Finite R (P.X (n : ℤ)) := (hTerms (n : ℤ)).1
    have : Module.Projective R (P.X ((n : ℤ) + 1)) := (hTerms ((n : ℤ) + 1)).2
    refine P.subsingleton_homology_of_forall_subsingleton
      (i := (n : ℤ) - 1) (j := (n : ℤ)) (k := (n : ℤ) + 1) (by simp) (by simp) ?_
    intro I hI
    let p : PrimeSpectrum R := ⟨I, hI.isPrime⟩
    exact hFibres p n hn

end HodgeAtoms
