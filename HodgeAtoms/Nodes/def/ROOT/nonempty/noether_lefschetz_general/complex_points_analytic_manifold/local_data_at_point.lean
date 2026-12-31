module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import Hironaka.Algebra.Proj.Dehomogenize
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.projectiveAffineCoords
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.CategoryTheory.Countable
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Data.Finsupp.Weight

@[expose] public section

open Set Topology HodgeAtoms
open scoped Manifold ContDiff

/-- At every point `p` of the projective zero locus of a smooth cubic, some standard affine
chart applies: the dehomogenized equation has a nonzero partial derivative there, and after
permuting coordinates so that this is the last coordinate, the normalized dehomogenized
equation vanishes at `p`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.local_data_at_point"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.local_data_at_point»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (p : cubicFourfoldComplexPoints F hF hhom) :
    ∃ (j : Fin 6) (_hj : p.1.rep j ≠ 0)
      (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) (i : Fin 5)
      (s : Fin 4 ⊕ Fin 1 ≃ Fin 5),
      s (Sum.inr 0) = i ∧
      let f : MvPolynomial (Fin 5) ℂ :=
        MvPolynomial.rename e.symm (AlgebraicGeometry.Proj.dehomogenize ℂ j F)
      MvPolynomial.eval (fun k => projectiveAffineCoords p.1 j (e k).1) (MvPolynomial.pderiv i f) ≠ 0 ∧
      let P : Fin 1 → MvPolynomial (Fin 4 ⊕ Fin 1) ℂ :=
        fun _ => MvPolynomial.rename s.symm f
      let G : (Fin 4 → ℂ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
        fun q t => MvPolynomial.eval (Sum.elim q.1 q.2) (P t)
      let a : Fin 4 → ℂ := fun k => projectiveAffineCoords p.1 j (e (s (Sum.inl k))).1
      let b : Fin 1 → ℂ := fun k => projectiveAffineCoords p.1 j (e (s (Sum.inr k))).1
      G (a, b) = 0 := by
  classical
  have hrep : MvPolynomial.eval p.1.rep F = 0 := by
    have hp : p.1 ∈ TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := p.2
    rw [TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom)] at hp
    exact hp 0
  obtain ⟨j, hj, e, i, hderiv⟩ :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian»
      F hF hhom hsmooth p.1.rep p.1.rep_ne_zero hrep
  obtain ⟨s, hsi⟩ : ∃ s : Fin 4 ⊕ Fin 1 ≃ Fin 5, s (Sum.inr 0) = i := by
    exact ⟨finSumFinEquiv.trans (Equiv.swap (finSumFinEquiv (Sum.inr 0)) i), by simp⟩
  let f := MvPolynomial.rename e.symm (AlgebraicGeometry.Proj.dehomogenize ℂ j F)
  have hf : f =
      MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
        (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
          else MvPolynomial.X (e.symm ⟨k, hk⟩)) F := by
    simp only [f, AlgebraicGeometry.Proj.dehomogenize, MvPolynomial.rename_aeval,
      apply_dite, map_one, MvPolynomial.rename_X]
    rw [MvPolynomial.aeval_eq_eval₂Hom]
  refine ⟨j, hj, e, i, s, hsi, ?_, ?_⟩
  · change MvPolynomial.eval _ (MvPolynomial.pderiv i f) ≠ 0
    rw [hf]
    exact hderiv
  · have h0 :=
      («def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.chart_equation_at_point»
        F hF hhom p.1.rep hrep j hj e).2
    funext t
    show MvPolynomial.eval (Sum.elim (fun k => projectiveAffineCoords p.1 j (e (s (Sum.inl k))).1)
      (fun k => projectiveAffineCoords p.1 j (e (s (Sum.inr k))).1))
      (MvPolynomial.rename s.symm f) = 0
    rw [MvPolynomial.eval_rename]
    have hcomp :
        (Sum.elim (fun k => projectiveAffineCoords p.1 j (e (s (Sum.inl k))).1)
          (fun k => projectiveAffineCoords p.1 j (e (s (Sum.inr k))).1)) ∘ s.symm =
          fun k => p.1.rep (e k).1 / p.1.rep j := by
      funext k
      cases hs : s.symm k with
      | inl m =>
        simp only [Function.comp_apply, hs, Sum.elim_inl]
        have hsk : s (Sum.inl m) = k := by
          rw [← hs]; exact Equiv.apply_symm_apply s k
        rw [hsk]
        rfl
      | inr m =>
        simp only [Function.comp_apply, hs, Sum.elim_inr]
        have hsk : s (Sum.inr m) = k := by
          rw [← hs]; exact Equiv.apply_symm_apply s k
        rw [hsk]
        rfl
    rw [hcomp, hf]
    exact h0
