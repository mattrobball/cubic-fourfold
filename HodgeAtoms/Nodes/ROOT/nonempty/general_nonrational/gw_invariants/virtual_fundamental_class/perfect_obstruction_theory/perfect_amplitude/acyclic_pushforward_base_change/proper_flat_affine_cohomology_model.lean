module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.proper_flat_affine_cohomology_model_ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.proper_flat_affine_cohomology_model_base_change

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Over an affine open of the base, a bounded finite projective complex computes the
cohomology of a finitely presented module flat over the base, compatibly with every scalar
extension. -/
@[blueprint "proper_flat_affine_cohomology_model"]
theorem properFlatAffineCohomologyModel {C S : Scheme.{u}} (π : C ⟶ S)
    [IsProper π] [LocallyOfFinitePresentation π]
    (E : C.Modules) (hE : E.IsFinitePresentation)
    (hEflat : ∀ (V : S.Opens) (hV : IsAffineOpen V),
      letI : (pullback (hV.fromSpec) π).Over (Spec (.of Γ(S, V))) :=
        ⟨pullback.fst (hV.fromSpec) π⟩
      ∀ (x : ↥(pullback (hV.fromSpec) π)),
        letI : Module (Γ(S, V))
          (((Scheme.Modules.pullback (pullback.snd (hV.fromSpec) π)).obj E).presheaf.stalk x) :=
            ((Scheme.Modules.pullback (pullback.snd (hV.fromSpec) π)).obj E).stalkBaseModule
              x (Γ(S, V))
        Module.Flat (Γ(S, V))
          (((Scheme.Modules.pullback (pullback.snd (hV.fromSpec) π)).obj E).presheaf.stalk x))
    (U : S.Opens) (hU : IsAffineOpen U) :
    ∃ (P : CochainComplex (ModuleCat.{u} Γ(S, U)) ℤ) (b : ℕ),
      P.IsStrictlyGE 0 ∧ P.IsStrictlyLE (b : ℤ) ∧
      (∀ j, Module.Finite Γ(S, U) (P.X j) ∧ Module.Projective Γ(S, U) (P.X j)) ∧
      Nonempty (P.homology 0 ≃ₗ[Γ(S, U)] Γ((Scheme.Modules.pushforward π).obj E, U)) ∧
      (∀ i : ℕ, Nonempty (P.homology (i : ℤ) ≃+ Scheme.Modules.cohomologyOn E i (π ⁻¹ᵁ U))) ∧
      (∀ (A : Type u) [CommRing A] (f : Γ(S, U) →+* A) (i : ℕ),
        Nonempty ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.up ℤ)).obj
          P).homology (i : ℤ) ≃+ Scheme.Modules.Cohomology
            ((Scheme.Modules.pullback
              (pullback.snd (Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec) π)).obj E) i)) ∧
      ∀ (p : PrimeSpectrum Γ(S, U)) (i : ℕ),
        Nonempty ((((ModuleCat.extendScalars.{u, u, u}
          (algebraMap Γ(S, U) p.asIdeal.ResidueField)).mapHomologicalComplex (.up ℤ)).obj
          P).homology (i : ℤ) ≃+ Scheme.Modules.Cohomology
            ((Scheme.Modules.pullback (π.fiberι (hU.fromSpec p))).obj E) i) := by
  rcases properFlatAffineCohomologyModelOrdinary π E hE hEflat U hU with
    ⟨P, b, hGE, hLE, hP, h0, hi, n, V, hV, hcover, ψ, hψ⟩
  have hBC := properFlatAffineCohomologyModelBaseChange π E hE hEflat U hU
    P b hGE hLE hP n V hV hcover ⟨ψ, hψ⟩
  exact ⟨P, b, hGE, hLE, hP, h0, hi, hBC.1, hBC.2⟩

end HodgeAtoms
