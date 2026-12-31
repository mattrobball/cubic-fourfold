module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
import TauCeti.RingTheory.Invariant.EquivalenceRelation.Basic

/-!
# Integrality and orbit fibers for an affine finite étale equivalence relation

Given affine schemes `U` and `R` and a finite étale equivalence relation `s, t : R ⟶ U`, the
equalizer subring `C = {a ∈ Γ(U, ⊤) | s#(a) = t#(a)}` is integral in `Γ(U, ⊤)`, the map
`Spec Γ(U, ⊤) → Spec C` is surjective, and its fibers are exactly the `R`-orbits
(Stacks Project, Lemmas 39.23.4 (Tag 03BJ) and 39.23.6 (Tag 03BL)).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- For a finite étale equivalence relation `s, t : R ⟶ U` on affine schemes `U, R`, the
equalizer subring `C = RingHom.eqLocus (s.appTop).hom (t.appTop).hom` makes `Γ(U, ⊤)` integral
over `C`, induces a surjection on prime spectra, and identifies two primes of `Γ(U, ⊤)` if and
only if they are related by a prime of `Γ(R, ⊤)` via `t` and `s`
(Stacks Project, Lemma 39.23.4 (Tag 03BJ) for integrality and Lemma 39.23.6 (Tag 03BL) for the
spectrum surjection and orbit fibers; Lemma 29.49.2 (Tag 02KB) gives finite locally free from
finite plus étale, and `EtaleEquivRel.IsEquivalenceRelation` reflexivity/symmetry/transitivity
give the groupoid composition, identity and inverse). -/
@[blueprint "finite_inertia_of_separated.affine_finite_etale_equiv_rel_integral_orbits"]
theorem affine_finite_etale_equiv_rel_integral_orbits
    {U R : Scheme.{u}} [IsAffine U] [IsAffine R]
    {s t : R ⟶ U} (hRel : EtaleEquivRel s t) [IsFinite s] [IsFinite t] :
    let C := RingHom.eqLocus (s.appTop).hom (t.appTop).hom
    C.subtype.IsIntegral ∧
      Function.Surjective (PrimeSpectrum.comap C.subtype) ∧
      ∀ p₀ p₁ : PrimeSpectrum Γ(U, ⊤),
        PrimeSpectrum.comap C.subtype p₀ = PrimeSpectrum.comap C.subtype p₁ ↔
          ∃ q : PrimeSpectrum Γ(R, ⊤),
            PrimeSpectrum.comap (t.appTop).hom q = p₀ ∧
            PrimeSpectrum.comap (s.appTop).hom q = p₁ := by
  let : Algebra Γ(U, ⊤) Γ(R, ⊤) := (s.appTop).hom.toAlgebra
  have : IsEquivalenceRelation s t := hRel.swap.isEquivalenceRelation
  have : Etale s := hRel.etale_s
  have h : (algebraMap Γ(U, ⊤) Γ(R, ⊤)).IsSpecEquivRel (t.appTop).hom :=
    s.isSpecEquivRel_appTop t
  have : Module.Finite Γ(U, ⊤) Γ(R, ⊤) := s.finite_appTop
  have : Module.Flat Γ(U, ⊤) Γ(R, ⊤) := HasRingHomProperty.appTop @Flat s inferInstance
  have : Algebra.FinitePresentation Γ(U, ⊤) Γ(R, ⊤) :=
    HasRingHomProperty.appTop @LocallyOfFinitePresentation s inferInstance
  have : Module.FinitePresentation Γ(U, ⊤) Γ(R, ⊤) :=
    Module.FinitePresentation.of_finite_of_finitePresentation Γ(U, ⊤) Γ(R, ⊤)
  have : Module.Projective Γ(U, ⊤) Γ(R, ⊤) :=
    Module.Flat.projective_of_finitePresentation (R := Γ(U, ⊤)) (M := Γ(R, ⊤))
  refine ⟨h.isIntegral.isIntegral, h.comap_subtype_eqLocus_surjective, fun p₀ p₁ => ?_⟩
  exact (eq_comm.trans h.comap_subtype_eqLocus_eq_iff).trans (exists_congr fun _ => and_comm)

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
