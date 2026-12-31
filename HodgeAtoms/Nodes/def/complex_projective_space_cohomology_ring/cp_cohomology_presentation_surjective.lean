module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».complex_projective_space_cohomology_ring.cp_hyperplane_pow_zero
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.coefficient_cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_ne_zero
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Topology.Separation.GDelta
@[expose] public section
open CategoryTheory
namespace HodgeAtoms
/-- For every integer `r ≥ 1`, the `ℚ`-algebra homomorphism `ℚ[t]/(t^r) → H*(ℂℙ^{r-1}; ℚ)`
sending `t` to the rational first Chern class `h ∈ H²(ℂℙ^{r-1}; ℚ)` of the weight-one associated
line bundle is surjective. -/
@[blueprint "cp_cohomology_presentation_surjective"]
theorem cpCohomologyPresentationSurjective (r : ℕ) (hr : 1 ≤ r) :
    let X : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
    let H : ℕ → Type := fun n ↦ X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
    let c₁Z := integralLineFirstChernClass
      (TauCeti.ComplexProjectiveSpace (r - 1)) ℂ
      (HodgeAtoms.weightOneLineBundle (r - 1)).Fiber (Module.finrank_self ℂ)
    let h : H 2 := (HodgeAtoms.integralCoefficientMap X 2).hom c₁Z
    let J : Ideal (MvPolynomial Unit ℚ) := Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r}
    let ev : MvPolynomial Unit ℚ →ₐ[ℚ] DirectSum ℕ H :=
      (Polynomial.aeval (DirectSum.of H 2 h)).comp (MvPolynomial.uniqueAlgEquiv ℚ Unit).toAlgHom
    Function.Surjective (Ideal.Quotient.liftₐ J ev
      (fun p hp ↦ by
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        have h0 : (DirectSum.of H 2 h) ^ r = 0 := cpHyperplanePowZero r hr
        simp [ev, map_mul, map_pow, h0])) := by
  classical
  intro X H c₁Z h J ev
  let power := singularCohomologyCupPower X h
  let c := rationalToComplexCohomology X
  let aZ := (cochainModelComparison ℤ X 2).inv c₁Z
  have haZ : (cochainModelComparison ℤ X 2).hom aZ = c₁Z := by
    change ((cochainModelComparison ℤ X 2).inv ≫
      (cochainModelComparison ℤ X 2).hom) c₁Z = c₁Z
    rw [Iso.inv_hom_id]
    rfl
  have hc : c 2 h = complexIntegralClass X 2 aZ := by
    unfold complexIntegralClass
    rw [haZ]
    rfl
  have hne (k : ℕ) (hk : k ≤ r - 1) : power.1 k ≠ 0 := by
    intro hz
    have heq := coefficient_cup_power X h k
    change c (2 * k) (power.1 k) =
      (singularCohomologyCupPower X (K := ℂ) (c 2 h)).1 k at heq
    rw [hz, map_zero, hc] at heq
    exact topologicalChernClass_cupPower_ne_zero (r - 1) k hk heq.symm
  have hevX : ev (MvPolynomial.X ()) = DirectSum.of H 2 h := by
    simp [ev]
  have hev : Function.Surjective ev := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero ev⟩
    | add a b ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p + q, by rw [map_add, hp, hq]⟩
    | of d y =>
      have hzero (hz : Subsingleton (H d)) : ∃ p, ev p = DirectSum.of H d y :=
        ⟨0, by rw [Subsingleton.elim y 0, map_zero, map_zero]⟩
      rcases Nat.even_or_odd d with ⟨k, hkd⟩ | hodd
      · have hd : d = 2 * k := hkd.trans (two_mul k).symm
        clear hkd
        subst d
        by_cases hk : k ≤ r - 1
        · have hdim : Module.finrank ℚ (H (2 * k)) = 1 := by
            have hdegree : Even (2 * k) ∧ 2 * k ≤ 2 * (r - 1) :=
              ⟨⟨k, two_mul k⟩, Nat.mul_le_mul_left 2 hk⟩
            simpa [hdegree] using
              TauCeti.ComplexProjectiveSpace.finrank_singularCohomology (n := r - 1) ℚ (2 * k)
          obtain ⟨q, hq⟩ := (finrank_eq_one_iff_of_ne_zero' (power.1 k) (hne k hk)).mp hdim y
          refine ⟨q • (MvPolynomial.X ()) ^ k, ?_⟩
          rw [map_smul, map_pow, hevX, ← power.2.2.2.1 k, ← DirectSum.of_smul, hq]
        · exact hzero (ModuleCat.subsingleton_of_isZero
            (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt
              (n := r - 1) (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) (by omega)))
      · exact hzero (ModuleCat.subsingleton_of_isZero
          (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd
            (n := r - 1) (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) hodd))
  intro x
  obtain ⟨p, hp⟩ := hev x
  exact ⟨Ideal.Quotient.mk J p, hp⟩
end HodgeAtoms
