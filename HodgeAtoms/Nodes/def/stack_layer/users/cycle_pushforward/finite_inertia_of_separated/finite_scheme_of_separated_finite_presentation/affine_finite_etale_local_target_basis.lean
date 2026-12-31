module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation.affine_finite_etale_local_target_basis_fiber_selection
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation.affine_finite_etale_local_target_basis_spread

/-!
# Local target basis for an affine finite étale equivalence relation

Given a finite étale equivalence relation `s, t : R ⟶ U` on affine schemes whose equalizer subring
`C` is integral in `A = Γ(U, ⊤)` with `R`-orbit fibers and for which `t#(A)` generates `B = Γ(R, ⊤)`
as an `s#(A)`-module, locally on `Spec C` there exist finitely many elements `a_1, ..., a_d ∈ A`
(with `d > 0`) whose `t#`-images form an `s#(A_f)`-basis of `B_{s#(f)}`
(Stacks Project, Proposition 39.23.9, Tag 03BM).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- Under the hypotheses of Stacks Project Proposition 39.23.9 (Tag 03BM) for a finite étale
equivalence relation `s, t : R ⟶ U` on affine schemes with `t#(Γ(U, ⊤))` generating `Γ(R, ⊤)`
over `s#(Γ(U, ⊤))`, integrality of `Γ(U, ⊤)` over the equalizer subring `C`, and `R`-orbit
fibers of `Spec Γ(U, ⊤) → Spec C`: every prime `p` of `C` has a principal open neighborhood
`D(f)` over which `d > 0` elements `a_i ∈ Γ(U, ⊤)` have `t#`-images forming a basis of
`Γ(R, ⊤)_{s#(f)}` over `Γ(U, ⊤)_f` via `s#`. -/
@[blueprint "finite_inertia_of_separated.affine_finite_etale_local_target_basis"]
theorem affine_finite_etale_local_target_basis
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
      ∃ (f : RingHom.eqLocus (s.appTop).hom (t.appTop).hom) (_ : f ∉ p.asIdeal)
        (d : ℕ) (_ : 0 < d) (a : Fin d → Γ(U, ⊤)),
        let Af := Localization.Away (f : Γ(U, ⊤))
        let Bf := Localization.Away ((s.appTop).hom (f : Γ(U, ⊤)))
        let σf : Af →+* Bf := IsLocalization.map Bf (s.appTop).hom
          (show Submonoid.powers (f : Γ(U, ⊤)) ≤
              Submonoid.comap (s.appTop).hom (Submonoid.powers ((s.appTop).hom (f : Γ(U, ⊤)))) from
            Submonoid.powers_le.mpr (Submonoid.mem_powers ((s.appTop).hom (f : Γ(U, ⊤)))))
        letI : Algebra Af Bf := σf.toAlgebra
        let v : Fin d → Bf := fun i => algebraMap Γ(R, ⊤) Bf ((t.appTop).hom (a i))
        LinearIndependent Af v ∧ Submodule.span Af (Set.range v) = ⊤ := by
  intro p
  obtain ⟨d, hd, a, hFiber⟩ :=
    affine_finite_etale_local_target_basis_fiber_selection hRel hInt hOrb hGen p
  obtain ⟨f, hf, hBasis⟩ :=
    affine_finite_etale_local_target_basis_spread hRel p d hd a hFiber
  exact ⟨f, hf, d, hd, a, hBasis⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
