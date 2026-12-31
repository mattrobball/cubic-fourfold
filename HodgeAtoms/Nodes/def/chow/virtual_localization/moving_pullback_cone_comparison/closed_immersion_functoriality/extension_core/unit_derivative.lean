module
public import StacksFrontier.RingTheory.Smooth.NilpotentLiftQuotient
public import StacksFrontier.RingTheory.Derivation.Localization
public import Mathlib.RingTheory.Smooth.Basic

public section
open KaehlerDifferential
open scoped TensorProduct
namespace HodgeAtoms.Stack
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [Algebra.Smooth A R]

theorem coneSpecialization_detectDerivative {L : Type} [CommRing L]
    [Algebra A L] [Algebra R L] [IsScalarTower A R L]
    (a : R) (d : Derivation A R L) (hd : d a ≠ 0) :
    ∃ δ : Derivation A R R, algebraMap R L (δ a) ≠ 0 := by
  obtain ⟨s,hs⟩ := Module.Projective.out (R := R) (P := Ω[R⁄A])
  by_contra! h
  apply hd
  rw [← d.liftKaehlerDifferential_comp_D a, ← hs (D A R a), Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  let l := (Finsupp.lapply i) ∘ₗ s
  have hz : algebraMap R L (s (D A R a) i) = 0 :=
    h (KaehlerDifferential.linearMapEquivDerivation A R l)
  rw [map_smul, Algebra.smul_def, hz, zero_mul]

theorem coneSpecialization_unitDerivative (a : R) (δ : Derivation A R R) (hu : IsUnit (δ a)) :
    Algebra.Smooth A (R ⧸ Ideal.span {a}) := by
  have hfp : Algebra.FinitePresentation A (R ⧸ Ideal.span {a}) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  suffices Algebra.FormallySmooth A (R ⧸ Ideal.span {a}) from ⟨this,hfp⟩
  let f : Fin 1 → R := fun _ => a
  have h : {a} = Set.range f := Set.range_const.symm
  rw [h]
  let I := Ideal.span (Set.range f)
  let l := ((Ideal.Quotient.mkₐ R I).toLinearMap ∘ₗ
    (↑hu.unit⁻¹ • δ : Derivation A R R).liftKaehlerDifferential).liftBaseChange (R ⧸ I)
  refine Stacks.Algebra.FormallySmooth.quotient_span_of_retraction f
    (LinearMap.pi fun _ => l) ?_
  intro i
  ext j
  have hij : j = i := Subsingleton.elim _ _
  subst j
  have hh : (↑hu.unit⁻¹ : R) * δ a = 1 := hu.unit.inv_mul
  simp [l, f, smul_eq_mul]
  exact (congrArg (Ideal.Quotient.mk I) hh).trans (map_one _)

omit [Algebra.Smooth A R] in
theorem coneSpecialization_localizedDerivative (a : R) (δ : Derivation A R R)
    (S : Type) [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower A R S]
    [IsLocalization.Away (δ a) S] [Algebra.Smooth A S] :
    Algebra.Smooth A (S ⧸ Ideal.span {algebraMap R S a}) := by
  apply coneSpecialization_unitDerivative _ (Stacks.Derivation.localization δ
    (Submonoid.powers (δ a)) S)
  rw [Stacks.Derivation.localization_algebraMap]
  exact IsLocalization.Away.algebraMap_isUnit (δ a)

end HodgeAtoms.Stack
