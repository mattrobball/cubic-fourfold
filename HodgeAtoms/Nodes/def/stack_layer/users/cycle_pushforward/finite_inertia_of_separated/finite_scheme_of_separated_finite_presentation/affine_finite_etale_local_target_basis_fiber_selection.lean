module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation.affine_finite_etale_local_target_basis_fiber_selection_aux
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- A common tuple of target-map generators gives a basis in every residue-field fiber over a
point of the equalizer spectrum. -/
@[blueprint "finite_inertia_of_separated.affine_finite_etale_local_target_basis_fiber_selection"]
theorem affine_finite_etale_local_target_basis_fiber_selection
    {U R : Scheme.{u}} [IsAffine U] [IsAffine R]
    {s t : R ⟶ U} (hRel : EtaleEquivRel s t) [IsFinite s] [IsFinite t]
    (hInt : (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype.IsIntegral)
    (hOrb : ∀ p₀ p₁ : PrimeSpectrum Γ(U, ⊤),
      PrimeSpectrum.comap (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype p₀ =
        PrimeSpectrum.comap (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype p₁ ↔
        ∃ q : PrimeSpectrum Γ(R, ⊤),
          PrimeSpectrum.comap (t.appTop).hom q = p₀ ∧
          PrimeSpectrum.comap (s.appTop).hom q = p₁)
    (hGen : letI : Algebra Γ(U, ⊤) Γ(R, ⊤) := (s.appTop).hom.toAlgebra
      Submodule.span Γ(U, ⊤) (Set.range (t.appTop).hom) = ⊤) :
    ∀ p : PrimeSpectrum (RingHom.eqLocus (s.appTop).hom (t.appTop).hom),
      letI : Algebra Γ(U, ⊤) Γ(R, ⊤) := (s.appTop).hom.toAlgebra
      ∃ (d : ℕ) (_ : 0 < d) (a : Fin d → Γ(U, ⊤)),
        ∀ p₀ : PrimeSpectrum Γ(U, ⊤),
          PrimeSpectrum.comap (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype p₀ = p →
          let κ := p₀.asIdeal.ResidueField
          let v : Fin d → TensorProduct Γ(U, ⊤) κ Γ(R, ⊤) := fun i =>
            (1 : κ) ⊗ₜ[Γ(U, ⊤)] ((t.appTop).hom (a i))
          LinearIndependent κ v ∧ Submodule.span κ (Set.range v) = ⊤ := by
  classical
  -- the ring-level statement applied to the global sections
  letI : Algebra Γ(U, ⊤) Γ(R, ⊤) := (s.appTop).hom.toAlgebra
  have hEq : IsEquivalenceRelation s t := hRel.swap.isEquivalenceRelation
  have het : Etale s := hRel.etale_s
  have hSER : (s.appTop).hom.IsSpecEquivRel (t.appTop).hom := s.isSpecEquivRel_appTop t
  have hFin : Module.Finite Γ(U, ⊤) Γ(R, ⊤) := s.finite_appTop
  have hFlat : Module.Flat Γ(U, ⊤) Γ(R, ⊤) := HasRingHomProperty.appTop @Flat s inferInstance
  have hFPresA : Algebra.FinitePresentation Γ(U, ⊤) Γ(R, ⊤) :=
    HasRingHomProperty.appTop @LocallyOfFinitePresentation s inferInstance
  have hFinPres : Module.FinitePresentation Γ(U, ⊤) Γ(R, ⊤) :=
    Module.FinitePresentation.of_finite_of_finitePresentation Γ(U, ⊤) Γ(R, ⊤)
  have hProj : Module.Projective Γ(U, ⊤) Γ(R, ⊤) :=
    Module.Flat.projective_of_finitePresentation (R := Γ(U, ⊤)) (M := Γ(R, ⊤))
  exact exists_basis_fibers_aux (A := Γ(U, ⊤)) (B := Γ(R, ⊤)) (t := (t.appTop).hom)
    (h := hSER)

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
