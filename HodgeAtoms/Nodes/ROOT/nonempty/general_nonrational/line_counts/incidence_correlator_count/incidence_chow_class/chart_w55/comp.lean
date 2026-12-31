module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra









lemma projectiveCoordinatePoint_eq_of_unit_rescaling
    {K : Type} [CommRing K] [Algebra ℂ K]
    (u v : Fin 6 → K) (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (c : Kˣ) (huv : ∀ k, u k = (c : K) * v k) :
    projectiveCoordinatePoint (R := ℂ) u hu = projectiveCoordinatePoint (R := ℂ) v hv := by
  let cK : Γ(Spec (.of K), ⊤)ˣ := c.map (Scheme.ΓSpecIso (.of K)).inv.hom.toMonoidHom
  apply pullback.hom_ext
  · simp [projectiveCoordinatePoint]
  · dsimp only [projectiveCoordinatePoint]
    rw [pullback.lift_snd, pullback.lift_snd]
    refine TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
      (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0} ℤ)) _ _ cK (fun n a ha => ?_) _
    have hhomA : a.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule _ _).mp ha
    have hSc : MvPolynomial.eval₂ ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom) u a =
        (c : K) ^ n * MvPolynomial.eval₂ ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom) v a := by
      have huEq : u = fun i => (c : K) * v i := funext huv
      rw [huEq]
      rw [← MvPolynomial.eval_map, ← MvPolynomial.eval_map]
      exact (hhomA.map _).eval_smul (c : K) v
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, hSc, map_mul, map_pow, cK,
      Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_monoidHom_mk]
    rfl

lemma projectiveCoordinatePoint_naturality
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →+* S) (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c)
    (u : Fin 6 → R) (hu : Ideal.span (Set.range u) = ⊤)
    (v : Fin 6 → S) (hv : Ideal.span (Set.range v) = ⊤)
    (huv : ∀ k : Fin 6, f (u k) = v k) :
    Spec.map (CommRingCat.ofHom f) ≫ projectiveCoordinatePoint (R := ℂ) u hu =
      projectiveCoordinatePoint (R := ℂ) v hv := by
  apply pullback.hom_ext
  · dsimp only [projectiveCoordinatePoint]
    erw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext c
    exact hf c
  · dsimp only [projectiveCoordinatePoint]
    erw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Proj.fromOfGlobalSections_naturality]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, eq_intCast, map_intCast]
    · intro k
      have hNat := congrArg (fun ψ => ψ (u k)) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hNat
      change (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv (u k)) =
        (Scheme.ΓSpecIso (.of S)).inv (v k)
      rw [← hNat, huv k]

end HodgeAtoms.IncidenceChowClass
end
end
