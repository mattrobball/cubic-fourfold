module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Logic.Equiv.Prod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.open_fiber_smooth_zero_of_proper_lfp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.independence_polynomial_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family

import StacksFrontier.AlgebraicGeometry.Blowup.GlobalExceptionalCurveDifferentials
import Mathlib.Algebra.MvPolynomial.Eval

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- The smooth zero-dimensional incidence fibers form a Zariski-open locus in the affine space
of matrix entries. We encode a Zariski-open subset as a union of polynomial nonvanishing loci. -/
@[blueprint "incidence_kleiman_smooth_locus_open"]
theorem incidence_kleiman_smooth_locus_open
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (a b : ℕ) (hab : a + b = 4) :
    let I := ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6))
    let split := Equiv.sumArrowEquivProdArrow (Fin (a + 1) × Fin 6) (Fin (b + 1) × Fin 6) ℂ
    let M : (I → ℂ) → Matrix (Fin (a + 1)) (Fin 6) ℂ :=
      fun x => Matrix.of (Equiv.curry _ _ _ (split x).1)
    let N : (I → ℂ) → Matrix (Fin (b + 1)) (Fin 6) ℂ :=
      fun x => Matrix.of (Equiv.curry _ _ _ (split x).2)
    let good (x : I → ℂ) : Prop :=
      LinearIndependent ℂ (Sum.elim (M x).row (N x).row) ∧
        AlgebraicGeometry.SmoothOfRelativeDimension 0
          (((incidenceZeroIdeal a b F hhom (M x) (N x)).subschemeι) ≫
            (CategoryTheory.Limits.pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom))
    ∃ S : Set (MvPolynomial I ℂ), ∀ x : I → ℂ,
      good x ↔ ∃ D ∈ S, MvPolynomial.eval x D ≠ 0 := by
  classical
  obtain ⟨X, π, hprop, hlfp, hspec⟩ := universal_incidence_family F hhom a b hab
  haveI := hprop
  haveI := hlfp
  obtain ⟨SA, hAopen⟩ :=
    open_fiber_smooth_zero_of_proper_lfp (I := ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6)))
      (X := X) (π := π)
  obtain ⟨Δ, hΔne, hΔiff⟩ := independence_polynomial_iff a b hab
  refine ⟨{E | ∃ D ∈ SA, E = D * Δ}, fun x => ?_⟩
  -- local copies of the statement's `let`-bound matrices (same bodies, so everything is defeq)
  let split := Equiv.sumArrowEquivProdArrow (Fin (a + 1) × Fin 6) (Fin (b + 1) × Fin 6) ℂ
  let M : ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6) → ℂ) → Matrix (Fin (a + 1)) (Fin 6) ℂ :=
    fun x => Matrix.of (Equiv.curry _ _ _ (split x).1)
  let N : ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6) → ℂ) → Matrix (Fin (b + 1)) (Fin 6) ℂ :=
    fun x => Matrix.of (Equiv.curry _ _ _ (split x).2)
  obtain ⟨e, he⟩ := hspec x
  -- the structure map of the incidence zero scheme over `ℂ`
  let Tgt := (incidenceZeroIdeal a b F hhom (M x) (N x)).subschemeι ≫
    (CategoryTheory.Limits.pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom)
  -- smoothness of the two structure maps agrees, since they differ by the isomorphism `e`
  have hSmooth : SmoothOfRelativeDimension 0 Tgt ↔
      SmoothOfRelativeDimension 0 (pullback.snd π (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)))) := by
    constructor
    · intro h
      haveI := h
      exact Stacks.AlgebraicGeometry.smoothOfRelativeDimension_of_iso (pullback.snd π (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)))) Tgt
        e.symm (Iso.refl _) (by
          rw [Iso.refl_hom, Category.comp_id]
          show e.inv ≫ pullback.snd π (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))) = Tgt
          rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
    · intro h
      haveI := h
      exact Stacks.AlgebraicGeometry.smoothOfRelativeDimension_of_iso Tgt (pullback.snd π (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))))
        e (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id]; exact he)
  -- the evaluation point of (B) is definitionally `x` under the `let`s
  have hxev : (Sum.elim (fun p => M x p.1 p.2) (fun p => N x p.1 p.2)) = x := by
    funext s
    cases s with
    | inl p => rfl
    | inr p => rfl
  show (LinearIndependent ℂ (Sum.elim (M x).row (N x).row) ∧
      SmoothOfRelativeDimension 0 Tgt) ↔ _
  constructor
  · rintro ⟨hLi, hSm⟩
    rw [hSmooth] at hSm
    obtain ⟨D, hDSA, hDne⟩ := (hAopen x).mp hSm
    rw [hΔiff (M x) (N x), hxev] at hLi
    exact ⟨D * Δ, ⟨D, hDSA, rfl⟩, by
      rw [MvPolynomial.eval_mul]
      exact mul_ne_zero hDne hLi⟩
  · rintro ⟨E, ⟨D, hDSA, rfl⟩, hEne⟩
    rw [MvPolynomial.eval_mul] at hEne
    have hDne : MvPolynomial.eval x D ≠ 0 := fun h => hEne (by rw [h, zero_mul])
    have hΔne' : MvPolynomial.eval x Δ ≠ 0 := fun h => hEne (by rw [h, mul_zero])
    refine ⟨(hΔiff (M x) (N x)).mpr (by rwa [hxev]), ?_⟩
    rw [hSmooth]
    exact (hAopen x).mpr ⟨D, hDSA, hDne⟩

end HodgeAtoms
