module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Algebra.MvPolynomial.Basic
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.ClosedPoints
import StacksFrontier.AlgebraicGeometry.Chow.PointClosureRelativeClosure
import StacksFrontier.AlgebraicGeometry.Chow.RelativeDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- To produce an étale monomial chart at every point over the closed point of the base, it
suffices to produce one at every closed point lying over the closed point. This uses openness
of the range of an étale morphism and existence of a closed point in the closure of any point
of a proper model. -/
theorem monomial_chart_of_closed {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra ℚ R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 toK]
    (M : TauCeti.Model R K C toK) [M.IsProper] {π : R}
    (hclosed : ∀ x : M.total, IsClosed ({x} : Set M.total) →
      M.toBase x = IsLocalRing.closedPoint R →
      ∃ (a b : ℕ) (U : Scheme.{u}) (φ : U ⟶ M.total)
        (ψ : U ⟶ Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span
          {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))),
        0 < a ∧ Etale φ ∧ Etale ψ ∧
          φ ≫ M.toBase = ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) ∧
          x ∈ Set.range φ)
    (x : M.total) (hx : M.toBase x = IsLocalRing.closedPoint R) :
    ∃ (a b : ℕ) (U : Scheme.{u}) (φ : U ⟶ M.total)
      (ψ : U ⟶ Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span
        {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))),
      0 < a ∧ Etale φ ∧ Etale ψ ∧
        φ ≫ M.toBase = ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) ∧
        x ∈ Set.range φ := by
  classical
  haveI : T0Space M.total := (Stacks.Chow.scheme_t0Space_and_quasiSober M.total).1
  haveI : CompactSpace M.total :=
    Stacks.AlgebraicGeometry.compactSpace_of_isProper M.toBase
  have hSclosed : IsClosed (closure ({x} : Set M.total)) := isClosed_closure
  have hSne : (closure ({x} : Set M.total)).Nonempty := ⟨x, subset_closure rfl⟩
  obtain ⟨x0, hx0cl, hx0closed⟩ :=
    Stacks.SerreAffinenessCriterion.exists_isClosed_singleton_mem hSclosed hSne
  have hx0base : M.toBase x0 = IsLocalRing.closedPoint R := by
    have hmem : M.toBase x0 ∈ closure ({M.toBase x} : Set (Spec (.of R))) :=
      Stacks.Chow.mem_closure_image_singleton M.toBase hx0cl
    rw [hx] at hmem
    have hclosedpt : IsClosed ({IsLocalRing.closedPoint R} : Set (Spec (.of R))) :=
      IsLocalRing.isClosed_singleton_closedPoint (R := R)
    have hmem' : M.toBase x0 ∈ ({IsLocalRing.closedPoint R} : Set (Spec (.of R))) :=
      closure_minimal (Set.Subset.refl _) hclosedpt hmem
    exact Set.mem_singleton_iff.mp hmem'
  obtain ⟨a, b, U, φ, ψ, ha, hφ, hψ, hcomp, hx0range⟩ :=
    hclosed x0 hx0closed hx0base
  have hopen : IsOpen (Set.range φ) :=
    (Stacks.AlgebraicGeometry.isOpenMap_of_etale φ hφ).isOpen_range
  have hxrange : x ∈ Set.range φ := by
    by_contra hxnot
    have hsub : closure ({x} : Set M.total) ⊆ (Set.range φ)ᶜ := by
      refine closure_minimal ?_ hopen.isClosed_compl
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      simpa using hxnot
    exact (hsub hx0cl) hx0range
  exact ⟨a, b, U, φ, ψ, ha, hφ, hψ, hcomp, hxrange⟩

end HodgeAtoms.Stack
