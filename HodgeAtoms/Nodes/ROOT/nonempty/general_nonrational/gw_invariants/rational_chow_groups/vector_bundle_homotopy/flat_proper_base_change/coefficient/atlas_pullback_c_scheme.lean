module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteOverFieldStalks
public import TauCeti.AlgebraicGeometry.Morphisms.NoetherianAlteration
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecialFibreDimension

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The scheme-theoretic part of `flatProperAtlasPullbackCChart`: the
pullback `C = U_W ×_{U_V} A` of the finite flat chart `h` along `φ` is
locally Noetherian, finite and flat over `A`, its fibre over the generic
point `a` is finite, and every point of that fibre is a generic point of
`C` lying over a generic point of `U_W`. Step of
`stack_flat_proper_atlas_pullback_c_chart`. -/
@[blueprint "stack_flat_proper_atlas_pullback_c_scheme"]
theorem flatProperAtlasPullbackCScheme {U_W U_V A : Scheme.{u}}
    {h : U_W ⟶ U_V} {φ : A ⟶ U_V} {a : A} {b : U_V}
    (hf : IsFinite h) (hfl : Flat h) (hAnoeth : IsLocallyNoetherian A)
    (haGen : a ∈ genericPoints A) (hbGen : b ∈ genericPoints U_V)
    (hφa : φ a = b) :
    ∃ (C : Scheme.{u}) (_ : IsLocallyNoetherian C) (f : C ⟶ A)
      (_ : IsFinite f) (_ : Flat f) (ψ : C ⟶ U_W),
      CategoryTheory.IsPullback ψ f h φ ∧ Finite (f.fiber a) ∧
      (∀ x : f.fiber a, f.fiberι a x ∈ genericPoints C) ∧
      (∀ x : f.fiber a, ψ (f.fiberι a x) ∈ genericPoints U_W) := by
  haveI := hf
  haveI := hfl
  haveI := hAnoeth
  refine ⟨Limits.pullback h φ, inferInstance, Limits.pullback.snd h φ,
    inferInstance, inferInstance, Limits.pullback.fst h φ,
    IsPullback.of_hasPullback h φ, ?_, ?_, ?_⟩
  · haveI : IsFinite ((Limits.pullback.snd h φ).fiberToSpecResidueField a) :=
      inferInstance
    exact Stacks.AlgebraicGeometry.finite_of_isFinite_over_field (A.residueField a)
      ((Limits.pullback.snd h φ).fiberToSpecResidueField a)
  · intro x
    apply Scheme.Hom.IsFiniteOverGenericPoints.mem_genericPoints
      (Scheme.Hom.isFiniteOverGenericPoints_of_isFinite (Limits.pullback.snd h φ))
    have hfx := Stacks.Chow.base_fiberι (Limits.pullback.snd h φ) a x
    rw [hfx]
    exact haGen
  · intro x
    apply Scheme.Hom.IsFiniteOverGenericPoints.mem_genericPoints
      (Scheme.Hom.isFiniteOverGenericPoints_of_isFinite h)
    have hfx := Stacks.Chow.base_fiberι (Limits.pullback.snd h φ) a x
    have hcond0 : Limits.pullback.fst h φ ≫ h = Limits.pullback.snd h φ ≫ φ :=
      Limits.pullback.condition
    have hcond : h (Limits.pullback.fst h φ ((Limits.pullback.snd h φ).fiberι a x)) =
        φ ((Limits.pullback.snd h φ) ((Limits.pullback.snd h φ).fiberι a x)) := by
      have happ := congrArg (fun k : Limits.pullback h φ ⟶ U_V =>
        k.base ((Limits.pullback.snd h φ).fiberι a x)) hcond0
      simpa [Scheme.Hom.comp_base] using happ
    have hψ : h (Limits.pullback.fst h φ ((Limits.pullback.snd h φ).fiberι a x)) = b := by
      have e1 : h (Limits.pullback.fst h φ ((Limits.pullback.snd h φ).fiberι a x)) =
          φ ((Limits.pullback.snd h φ) ((Limits.pullback.snd h φ).fiberι a x)) := hcond
      rw [e1, hfx, hφa]
    rw [hψ]
    exact hbGen

end HodgeAtoms.Stack
