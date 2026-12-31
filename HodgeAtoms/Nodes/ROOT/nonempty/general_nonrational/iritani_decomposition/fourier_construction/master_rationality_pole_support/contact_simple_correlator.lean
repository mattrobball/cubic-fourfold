module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_lines


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_transfer_of_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_uniform
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_correlator_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_word_expansion
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Adding new distinct orders or increasing either pure power preserves a zero word. -/
theorem contact_word_mono {R : Type*} [Ring R] [Algebra ℚ R]
    (eta psi lam : R) (hcomm_ep : Commute eta psi) (hcomm_el : Commute eta lam)
    (hcomm_pl : Commute psi lam) {K J : Finset ℕ} {l e L E : ℕ}
    (hK : K ⊆ J) (hl : l ≤ L) (he : e ≤ E)
    (h : eta * lam ^ l * psi ^ e *
      ((K.sort (· ≤ ·)).map fun k : ℕ => (eta + (k : ℚ) • psi) ^ (1 : ℕ)).prod = 0) :
    eta * lam ^ L * psi ^ E *
      ((J.sort (· ≤ ·)).map fun k : ℕ => (eta + (k : ℚ) • psi) ^ (1 : ℕ)).prod = 0 := by
  classical
  let S : Subring R := Subring.closure {eta, psi, lam}
  have hScomm : ∀ u v : S, u * v = v * u := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    apply Subtype.ext
    change u * v = v * u
    have hgen : ∀ x ∈ ({eta, psi, lam} : Set _),
        ∀ y ∈ ({eta, psi, lam} : Set _), Commute x y := by
      intro x hx y hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact Commute.refl _
      · exact hcomm_ep
      · exact hcomm_el
      · exact (hcomm_ep).symm
      · exact Commute.refl _
      · exact hcomm_pl
      · exact (hcomm_el).symm
      · exact (hcomm_pl).symm
      · exact Commute.refl _
    have hleft : ∀ y ∈ ({eta, psi, lam} : Set _), Commute u y := by
      intro y hy
      induction hu using Subring.closure_induction with
      | mem x hx => exact hgen x hx y hy
      | zero => exact Commute.zero_left y
      | one => exact Commute.one_left y
      | add _ _ _ _ ha hb => exact ha.add_left hb
      | neg _ _ ha => exact ha.neg_left
      | mul _ _ _ _ ha hb => exact ha.mul_left hb
    refine (?_ : Commute u v).eq
    induction hv using Subring.closure_induction with
    | mem y hy => exact hleft y hy
    | zero => exact Commute.zero_right u
    | one => exact Commute.one_right u
    | add _ _ _ _ ha hb => exact ha.add_right hb
    | neg _ _ ha => exact ha.neg_right
    | mul _ _ _ _ ha hb => exact ha.mul_right hb
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := hScomm }
  let eS : S := ⟨eta, Subring.subset_closure (by simp)⟩
  let pS : S := ⟨psi, Subring.subset_closure (by simp)⟩
  let lS : S := ⟨lam, Subring.subset_closure (by simp)⟩
  have hsort_coe : ∀ (T : Finset ℕ) (M : ℕ → ℕ),
      ((T.sort (· ≤ ·)).map fun k : ℕ => (eta + (k : ℚ) • psi) ^ M k).prod =
        ((∏ k ∈ T, (eS + (k : S) * pS) ^ M k : S) : R) := by
    intro T M
    have h1 : (∏ k ∈ T, (eS + (k : S) * pS) ^ M k) =
        ((T.sort (· ≤ ·)).map fun k : ℕ => (eS + (k : S) * pS) ^ M k).prod := by
      have hnd : (T.sort (· ≤ ·)).Nodup := T.sort_nodup _
      rw [← List.prod_toFinset _ hnd]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext k
      simp
    rw [h1, SubmonoidClass.coe_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_def]
    rw [SubmonoidClass.coe_pow]
    congr 1
    change eta + (k : ℚ) • psi = eta + ((k : ℕ) : R) * psi
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
  obtain ⟨dl, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨de, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [hsort_coe K (fun _ => 1)] at h
  rw [hsort_coe J (fun _ => 1)]
  let f := fun k : ℕ => (eS + (k : S) * pS) ^ (1 : ℕ)
  have hzero : eS * lS ^ l * pS ^ e * ∏ k ∈ K, f k = 0 := by
    apply Subtype.ext
    simpa only [Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_zero] using h
  have hzero' : eS * lS ^ (l+dl) * pS ^ (e+de) * ∏ k ∈ J, f k = 0 := by
    rw [← Finset.prod_sdiff hK, pow_add, pow_add]
    calc
      _ = (eS * lS ^ l * pS ^ e * ∏ k ∈ K, f k) *
          (lS ^ dl * pS ^ de * ∏ k ∈ J \ K, f k) := by ac_rfl
      _ = 0 := by rw [hzero, zero_mul]
  simpa only [Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_zero] using
    congrArg (fun z : S => (z : R)) hzero'

/-- A homogeneous expansion over the naturals computes the coefficient sum even
over a noncommutative insertion ring. -/
theorem contact_simple_polynomial_sum {H V : Type*} [Ring H] [AddCommMonoid V]
    (E b : H) (F : ℕ → H →+ V) (m e : ℕ) (s : Finset ℕ) (k i a : ℕ → ℕ)
    (hnat : (MvPolynomial.X false ^ e *
        ∏ r ∈ ((List.range m).map (· + 1)).toFinset,
          (MvPolynomial.X true + r • MvPolynomial.X false) ^ (1 : ℕ) :
          MvPolynomial Bool ℕ) =
      ∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j)) :
    (((List.range m).map (fun r => Polynomial.C E + (r + 1) • Polynomial.X)).prod *
      Polynomial.X ^ e).sum (fun j c => F j (E * c * b)) =
      ∑ j ∈ s, a j • F (k j) (E ^ (i j + 1) * b) := by
  let v : Bool → Polynomial (Polynomial ℕ) := fun t => if t then Polynomial.C Polynomial.X else Polynomial.X
  let l := (List.range m).map (· + 1)
  have hnd : l.Nodup := List.nodup_range.map (fun x y h => Nat.succ.inj h)
  have h : ((List.range m).map (fun r =>
      Polynomial.C (Polynomial.X : Polynomial ℕ) + (r + 1) • Polynomial.X)).prod * Polynomial.X ^ e =
      ∑ j ∈ s, a j • (Polynomial.C (Polynomial.X : Polynomial ℕ) ^ i j * Polynomial.X ^ k j) := by
    have ht := congrArg (MvPolynomial.eval₂Hom (Nat.castRingHom _) v) hnat
    simp only [map_mul, map_pow, map_prod, map_add, map_sum, map_nsmul, MvPolynomial.eval₂Hom_X',
      pow_one, v, Bool.false_eq_true, ↓reduceIte] at ht
    refine (mul_comm _ (Polynomial.X ^ e : Polynomial (Polynomial ℕ))).trans ?_
    erw [List.prod_toFinset _ hnd] at ht
    simpa only [l, List.map_map, Function.comp_def] using ht
  let φ := Polynomial.mapRingHom (Polynomial.aeval (R := ℕ) E).toRingHom
  have hφ : φ (Polynomial.C (Polynomial.X : Polynomial ℕ)) = Polynomial.C E := by
    change Polynomial.map _ _ = _
    rw [Polynomial.map_C]
    exact congrArg Polynomial.C (Polynomial.aeval_X E)
  have hx : φ Polynomial.X = Polynomial.X := Polynomial.map_X _
  have hp := congrArg φ h
  rw [map_mul, map_list_prod, List.map_map] at hp
  simp only [Function.comp_def, map_add, map_nsmul, map_pow, hφ, hx, map_sum, map_mul] at hp
  let f : Polynomial H →+ V :=
    { toFun := fun p => p.sum (fun j c => F j (E * c * b))
      map_zero' := by simp
      map_add' := fun p q => by apply Polynomial.sum_add_index <;> simp [mul_add, add_mul] }
  change f _ = _
  rw [hp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, ← Polynomial.C_pow, Polynomial.C_mul_X_pow_eq_monomial]
  change a j • (Polynomial.monomial (k j) (E ^ i j)).sum (fun j c => F j (E * c * b)) = _
  rw [Polynomial.sum_monomial_index _ _ (by simp), pow_succ']

/-- A uniform product with distinct positive orders gives the polynomial recurrence
for a last insertion, including the one-mark case. -/
theorem contact_simple_correlator
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (δ : effectiveNumericalCurveClasses Y.structureMap) (n : ℕ)
    (E : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (hw : ∀ β : representedStableMapNumericalFiber Y δ,
      ∃ (K : Finset ℕ) (_ : 0 ∉ K) (l e : ℕ),
        ∀ (st : ℕ), 2 ≤ st → ∀ (F : FiniteBorelDescendantStage PUnit.{1} (n + 1) st (2 * st)
          (borelApproximation (ComplexPoint Y.over) st) (borelApproximation PUnit.{1} st)),
          IsGeometricStableMapBorelStage Y (n + 1) β.val.2 st F →
          ∃ O : ContactStageOperators F
            (borelStageRestriction (ComplexPoint Y.over) st E)
            (borelStageRestriction (ComplexPoint Y.over) st (borelLambda (ComplexPoint Y.over) ℂ)),
            O.divisor.op * O.weight.op ^ l * O.psi ^ e *
              ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ (1 : ℕ)).prod = 0) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      ∃ m e : ℕ, ∀ xs : List H, xs.length = n → ∀ (q : ℕ) (b : H),
      (((List.range m).map (fun k => Polynomial.C E + (k + 1) • Polynomial.X)).prod *
        Polynomial.X ^ e).sum
        (fun j c => cor δ (q + j) xs (E * c * b)) = 0 := by
  classical
  refine fun B cor hgeo => ?_
  let I := ↥(representedStableMapNumericalFiber Y δ)
  choose K h0 l e hz using hw
  let m := Finset.univ.sup (fun β : I => (K β).sup id)
  let J := ((List.range m).map (· + 1)).toFinset
  let L := Finset.univ.sup l
  let p := Finset.univ.sup e
  have hsub (β : I) : K β ⊆ J := by
    intro r hr
    have hle : r ≤ m := le_trans (Finset.le_sup (f := id) hr)
      (Finset.le_sup (f := fun β : I => (K β).sup id) (Finset.mem_univ β))
    have hne : r ≠ 0 := by rintro rfl; exact h0 β hr
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨r-1, List.mem_range.mpr (by omega), by omega⟩)
  obtain ⟨s, k, i, a, hnat, hdeg⟩ := contactProduct_nat_expansion J p (fun _ => 1)
  have hrel := correlator_contact_relation_of_last_stage Y δ n s k i
    (fun j => Polynomial.C (a j : ℂ)) L B cor hgeo E (by
      intro st hst β F hF q gam
      by_cases hu : δ = 0 ∧ n + 1 < 3
      · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_
        rw [finiteBorelDescendantCoefficient_eq_zero_of_unstable _ _ _ _ _ _ _ _ hu, smul_zero]
      obtain ⟨O, ho⟩ := hz β st hst F hF
      have hm := contact_word_mono O.divisor.op O.psi O.weight.op O.commute.1
        O.commute.2.1 O.commute.2.2 (hsub β)
        (show l β ≤ L from Finset.le_sup (Finset.mem_univ β))
        (show e β ≤ p from Finset.le_sup (Finset.mem_univ β)) ho
      have hv := contact_transfer_singleton_last δ n st (2*st) F O
        J L p (fun _ => 1) s k i a hnat hdeg hm hu q gam
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hv
      by_cases ha : (a j : ℂ) = 0
      · simp [ha]
      · rw [Polynomial.support_C ha, Finset.sum_singleton, Polynomial.coeff_C_zero])
  refine ⟨m, p, ?_⟩
  intro xs hx q b
  refine (contact_simple_polynomial_sum E b (fun j => (cor δ (q+j) xs).toAddMonoidHom)
    m p s k i a hnat).trans ?_
  simpa only [map_natCast, nsmul_eq_mul, LinearMap.toAddMonoidHom_coe] using hrel q xs hx b

end HodgeAtoms
