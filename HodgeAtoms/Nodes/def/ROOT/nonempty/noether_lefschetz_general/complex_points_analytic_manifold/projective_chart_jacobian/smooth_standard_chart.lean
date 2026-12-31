module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import Mathlib.RingTheory.Smooth.Locus
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart.chart_open_immersion

public section

open MvPolynomial

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (v : Fin 6 → ℂ) (hFv : eval v F = 0)
    (j : Fin 6) (hvj : v j ≠ 0)
    (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) :
    let f : MvPolynomial (Fin 5) ℂ :=
      MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
        (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
          else MvPolynomial.X (e.symm ⟨k, hk⟩)) F
    let a : Fin 5 → ℂ := fun i => v (e i).1 / v j
    (ha : eval a f = 0) →
      (letI : (RingHom.ker (Ideal.Quotient.lift (Ideal.span {f}) (eval a)
          (fun g hg => by
            obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
            rw [map_mul, ha, mul_zero]))).IsPrime := RingHom.ker_isPrime _
       ; Algebra.IsSmoothAt ℂ
        (RingHom.ker (Ideal.Quotient.lift (Ideal.span {f}) (eval a) (fun g hg => by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
          rw [map_mul, ha, mul_zero])))) := by
  intro ha
  have _hFv := hFv
  have _hvj := hvj
  let f : MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
      (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
        else MvPolynomial.X (e.symm ⟨k, hk⟩)) F
  let S := MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}
  obtain ⟨ι, hι, heq, _⟩ :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart.chart_open_immersion» F hF hhom j e
  let : AlgebraicGeometry.IsOpenImmersion ι := hι
  let : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom := hX
  have hs : AlgebraicGeometry.Smooth
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℂ S))) := by
    rw [← heq]
    infer_instance
  have hr : (algebraMap ℂ S).Smooth :=
    AlgebraicGeometry.HasRingHomProperty.Spec_iff.mp hs
  let : Algebra.Smooth ℂ S := (RingHom.smooth_algebraMap).mp hr
  infer_instance
