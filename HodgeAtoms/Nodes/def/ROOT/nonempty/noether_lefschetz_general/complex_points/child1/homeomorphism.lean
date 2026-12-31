module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.LinearAlgebra.Projectivization.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

/-- For a nonzero homogeneous cubic whose native cubic scheme is smooth over `ℂ`, the
projective zero-locus subtype of its equation, with the quotient-induced analytic topology, is
homeomorphic to the analytic complex-point space of that native scheme. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism"]
lemma cubicFourfoldComplexPointsHomeomorph
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    letI : TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ)) :=
      TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
    let X : Type :=
      {p : Projectivization ℂ (Fin 6 → ℂ) //
        ∀ v : Fin 6 → ℂ, ∀ hv : v ≠ 0, Projectivization.mk ℂ v hv = p →
          MvPolynomial.eval v F = 0}
    Nonempty (X ≃ₜ ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)) := by
  let _ := hsmooth
  obtain ⟨e⟩ := zeroLocusComplexPointHomeomorph F hF hhom
  change (HodgeAtoms.cubicFourfoldComplexPoints F hF hhom : Type) ≃ₜ _ at e
  have hLocus : {p : Projectivization ℂ (Fin 6 → ℂ) | ∀ (v : Fin 6 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv = p → MvPolynomial.eval v F = 0} =
      TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := by
    ext p
    change (∀ (v : Fin 6 → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p →
        MvPolynomial.eval v F = 0) ↔ p ∈ TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F)
    have hEq (v : Fin 6 → ℂ) (hv : v ≠ 0) :
        Projectivization.mk ℂ v hv ∈ TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) ↔
          MvPolynomial.eval v F = 0 := by
      rw [TauCeti.complexProjectiveZeroLocus_mk_iff
        (d := fun _ : Fin 1 => 3) (fun _ => hhom) v hv]
      simp
    constructor
    · intro h
      rw [← p.mk_rep]
      exact (hEq p.rep p.rep_ne_zero).2 (h p.rep p.rep_ne_zero p.mk_rep)
    · intro h v hv hp
      exact (hEq v hv).1 (hp.symm ▸ h)
  exact ⟨(Homeomorph.setCongr hLocus).trans e⟩
