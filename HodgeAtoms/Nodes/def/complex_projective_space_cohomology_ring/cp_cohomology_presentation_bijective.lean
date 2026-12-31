module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».complex_projective_space_cohomology_ring.cp_hyperplane_pow_zero
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Minpoly.Field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.coefficient_cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_ne_zero
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- For every integer `r ≥ 1`, the `ℚ`-algebra homomorphism `ℚ[t]/(t^r) → H*(ℂℙ^{r-1}; ℚ)`
sending `t` to the rational first Chern class `h ∈ H²(ℂℙ^{r-1}; ℚ)` of the weight-one associated
line bundle is injective. -/
@[blueprint "cp_cohomology_presentation_bijective"]
theorem cpCohomologyPresentationBijective (r : ℕ) (hr : 1 ≤ r) :
    let X : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
    let H : ℕ → Type := fun n ↦
      X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
    let c₁Z := integralLineFirstChernClass
      (TauCeti.ComplexProjectiveSpace (r - 1)) ℂ
      (HodgeAtoms.weightOneLineBundle (r - 1)).Fiber
      (Module.finrank_self ℂ)
    let h : H 2 := (HodgeAtoms.integralCoefficientMap X 2).hom c₁Z
    let J : Ideal (MvPolynomial Unit ℚ) :=
      Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r}
    let ev : MvPolynomial Unit ℚ →ₐ[ℚ] DirectSum ℕ H :=
      (Polynomial.aeval (DirectSum.of H 2 h)).comp (MvPolynomial.uniqueAlgEquiv ℚ Unit).toAlgHom
    Function.Injective
      (Ideal.Quotient.liftₐ J ev
        (fun p hp ↦ by
          rw [Ideal.mem_span_singleton] at hp
          rcases hp with ⟨q, rfl⟩
          have h0 : (DirectSum.of H 2 h) ^ r = 0 := cpHyperplanePowZero r hr
          simp [ev, map_mul, map_pow, h0])) := by
  intro X H c₁Z h J ev
  have htop : (DirectSum.of H 2 h) ^ (r - 1) ≠ 0 := by
    intro hzero
    let c := fun n =>
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ X).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 n ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℂ X).1).hom).hom
    have hpower : (singularCohomologyCupPower X h).1 (r - 1) = 0 := by
      apply DirectSum.of_injective (β := H) (2 * (r - 1))
      rw [(singularCohomologyCupPower X h).2.2.2.1, hzero, map_zero]
    have hc : c 2 h = complexIntegralClass X 2 ((cochainModelComparison ℤ X 2).inv c₁Z) := by
      unfold complexIntegralClass
      have hcomp : (cochainModelComparison ℤ X 2).hom
          ((cochainModelComparison ℤ X 2).inv c₁Z) = c₁Z := by
        exact ConcreteCategory.congr_hom (cochainModelComparison ℤ X 2).inv_hom_id c₁Z
      rw [hcomp]
      rfl
    have hchange := coefficient_cup_power X h (r - 1)
    change c (2 * (r - 1)) ((singularCohomologyCupPower X h).1 (r - 1)) =
      (singularCohomologyCupPower X (K := ℂ) (c 2 h)).1 (r - 1) at hchange
    have hczero : c (2 * (r - 1)) 0 = 0 := map_zero _
    rw [hpower, hczero, hc] at hchange
    exact topologicalChernClass_cupPower_ne_zero (r - 1) (r - 1) le_rfl hchange.symm
  let u : DirectSum ℕ H := DirectSum.of H 2 h
  let _ : Ring (DirectSum ℕ H) :=
    { (inferInstance : Semiring (DirectSum ℕ H)),
      (inferInstance : AddCommGroup (DirectSum ℕ H)) with }
  let e := MvPolynomial.uniqueAlgEquiv ℚ Unit
  have hu : u ^ r = 0 := cpHyperplanePowZero r hr
  have hmin : minpoly ℚ u ∣ (Polynomial.X : Polynomial ℚ) ^ r :=
    minpoly.dvd ℚ u (p := Polynomial.X ^ r) ((Polynomial.aeval_X_pow (x := u)).trans hu)
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow (Polynomial.prime_X (R := ℚ)) r).mp hmin
  have hir : i = r := by
    by_contra hne
    have hi0 : u ^ i = 0 := by
      rw [← Polynomial.aeval_X_pow (R := ℚ) u (n := i)]
      exact minpoly.dvd_iff.mp hassoc.dvd
    have hs : r - 1 = i + (r - 1 - i) := by omega
    apply htop
    change u ^ (r - 1) = 0
    rw [hs, pow_add, hi0, zero_mul]
  subst i
  have hkernel (p : MvPolynomial Unit ℚ) (hp : ev p = 0) : p ∈ J := by
    have hp' : Polynomial.aeval u (e p) = 0 := hp
    obtain ⟨q, hq⟩ := hassoc.symm.dvd.trans (minpoly.dvd ℚ u hp')
    have he : e (MvPolynomial.X ()) = Polynomial.X := MvPolynomial.eval₂_X ..
    change p ∈ Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r}
    rw [Ideal.mem_span_singleton]
    refine ⟨e.symm q, e.injective ?_⟩
    simpa only [map_mul, map_pow, AlgEquiv.apply_symm_apply, he] using hq
  exact RingHom.lift_injective_of_ker_le_ideal (f := ev.toRingHom) J _
    (fun p hp ↦ hkernel p (RingHom.mem_ker.mp hp))

end HodgeAtoms
