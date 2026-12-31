module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation.affine_finite_etale_equiv_rel_integral_orbits
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation.affine_finite_etale_local_target_basis_spread.at_prime
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation.affine_finite_etale_local_target_basis_spread.from_local
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- A fixed tuple that is a basis in every residue-field fiber over a point of the equalizer
spectrum is a basis after localizing at some element of the equalizer outside that point. -/
@[blueprint "finite_inertia_of_separated.affine_finite_etale_local_target_basis_spread"]
theorem affine_finite_etale_local_target_basis_spread
    {U R : Scheme.{u}} [IsAffine U] [IsAffine R]
    {s t : R ⟶ U} (hRel : EtaleEquivRel s t) [IsFinite s] [IsFinite t]
    (p : PrimeSpectrum (RingHom.eqLocus (s.appTop).hom (t.appTop).hom))
    (d : ℕ) (hd : 0 < d) (a : Fin d → Γ(U, ⊤))
    (hFiber : ∀ p₀ : PrimeSpectrum Γ(U, ⊤),
      PrimeSpectrum.comap (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype p₀ = p →
      letI : Algebra Γ(U, ⊤) Γ(R, ⊤) := (s.appTop).hom.toAlgebra
      let κ := p₀.asIdeal.ResidueField
      let v : Fin d → TensorProduct Γ(U, ⊤) κ Γ(R, ⊤) := fun i =>
        (1 : κ) ⊗ₜ[Γ(U, ⊤)] ((t.appTop).hom (a i))
      LinearIndependent κ v ∧ Submodule.span κ (Set.range v) = ⊤) :
    ∃ (f : RingHom.eqLocus (s.appTop).hom (t.appTop).hom)
      (_ : f ∉ p.asIdeal),
      let Af := Localization.Away (f : Γ(U, ⊤))
      let Bf := Localization.Away ((s.appTop).hom (f : Γ(U, ⊤)))
      let σf : Af →+* Bf := IsLocalization.map Bf (s.appTop).hom
        (show Submonoid.powers (f : Γ(U, ⊤)) ≤
            Submonoid.comap (s.appTop).hom (Submonoid.powers ((s.appTop).hom (f : Γ(U, ⊤)))) from
          Submonoid.powers_le.mpr (Submonoid.mem_powers ((s.appTop).hom (f : Γ(U, ⊤)))))
      letI : Algebra Af Bf := σf.toAlgebra
      let v : Fin d → Bf := fun i => algebraMap Γ(R, ⊤) Bf ((t.appTop).hom (a i))
      LinearIndependent Af v ∧ Submodule.span Af (Set.range v) = ⊤ := by
  have hInt : (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype.IsIntegral :=
    (affine_finite_etale_equiv_rel_integral_orbits hRel).1
  have hLocal : ∀ p₀ : PrimeSpectrum Γ(U, ⊤),
      PrimeSpectrum.comap (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype p₀ = p →
      ∃ (g : Γ(U, ⊤)) (_ : g ∉ p₀.asIdeal),
        let Ag := Localization.Away g
        let Bg := Localization.Away ((s.appTop).hom g)
        let σg : Ag →+* Bg := IsLocalization.map Bg (s.appTop).hom
          (show Submonoid.powers g ≤
              Submonoid.comap (s.appTop).hom (Submonoid.powers ((s.appTop).hom g)) from
            Submonoid.powers_le.mpr (Submonoid.mem_powers ((s.appTop).hom g)))
        letI : Algebra Ag Bg := σg.toAlgebra
        let v : Fin d → Bg := fun i => algebraMap Γ(R, ⊤) Bg ((t.appTop).hom (a i))
        LinearIndependent Ag v ∧ Submodule.span Ag (Set.range v) = ⊤ := by
    intro p₀ hp₀
    exact affine_finite_etale_local_target_basis_spread_at_prime hRel p₀ d hd a
      (hFiber p₀ hp₀)
  exact affine_finite_etale_local_target_basis_spread_from_local hInt p d hd a hLocal

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
