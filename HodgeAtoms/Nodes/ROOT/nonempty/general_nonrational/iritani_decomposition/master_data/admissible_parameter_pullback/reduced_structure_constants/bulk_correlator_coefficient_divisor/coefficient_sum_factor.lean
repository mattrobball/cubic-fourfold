module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.interleavings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.one_list
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.one_list_signs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators

public section

open scoped Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The signed bulk coefficient factors under deletion of a set of even-degree labels. -/
theorem bulkCoefficient_divisor_factor
    {J : Type*} [Fintype J] [LinearOrder J]
    (deg : J → ℕ) (i j k : J) (S : Finset J)
    (hSeven : ∀ t ∈ S, Even (deg t))
    (Ac : (m : ℕ) → (Fin m → J) → ℂ)
    (pairing : J → ℂ)
    (hAc_div : ∀ {m : ℕ} (ℓ : Fin (m + 1) → J) (a : Fin (m + 1)),
      ℓ a ∈ S → Ac (m + 1) ℓ = pairing (ℓ a) * Ac m (fun i => ℓ (a.succAbove i)))
    (I : J → ℕ) :
    let w : J → ℤ := fun t => (deg t : ℤ)
    let epsExp : (len : ℕ) → (Fin len → J) → ℕ := fun len x =>
      ∑ a : Fin len, deg (x a) * (deg i + deg j + deg k +
        ∑ b ∈ Finset.univ.filter (· < a), deg (x b))
    let epsFun : (len : ℕ) → (Fin len → J) → ℤˣ := fun len x =>
      (-1 : ℤˣ) ^ epsExp len x
    let Ired : J → ℕ := fun t => if t ∈ S then 0 else I t
    bulkCoefficient w Ac epsFun I =
      bulkCoefficient w Ac epsFun Ired *
        ∏ t ∈ S, (pairing t) ^ I t / ((I t).factorial : ℂ) := by
  intro w epsExp epsFun Ired
  classical
  let weight : (len : ℕ) → (Fin len → J) → ℂ := fun len x =>
    (((epsFun len x : ℤ) : ℂ)) * (bulkKoszulSign w x : ℂ) * Ac len x
  let m : ℕ := ∑ j, I j
  let mred : ℕ := ∑ j, Ired j
  have hIred_apply : ∀ j, Ired j = if j ∈ S then 0 else I j := fun j => rfl
  have hcard : ∀ ℓ : Fin m → J, bulkProfile ℓ = I →
      (Finset.univ.filter (fun a : Fin m => ℓ a ∉ S)).card = mred := by
    intro ℓ hℓ
    rw [card_filter_notMem_eq_sum S I ℓ hℓ]
  have hbulk_eq : ∀ (K : J → ℕ),
      bulkCoefficient w Ac epsFun K =
        (∑ ℓ : {ℓ : Fin (∑ j, K j) → J // bulkProfile ℓ = K},
            weight (∑ j, K j) ℓ.1) / (((∑ j, K j).factorial : ℂ)) := by
    intro K
    simp only [bulkCoefficient]
    have hfilter :
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (∑ j, K j) → J => bulkProfile ℓ = K),
            ((epsFun _ ℓ : ℤ) : ℂ) * (bulkKoszulSign w ℓ : ℂ) * Ac _ ℓ /
              (((∑ j, K j).factorial : ℂ))) =
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (∑ j, K j) → J => bulkProfile ℓ = K),
            weight (∑ j, K j) ℓ) / (((∑ j, K j).factorial : ℂ)) := by
      rw [← Finset.sum_div]
    rw [hfilter]
    exact congrArg (fun z : ℂ => z / (((∑ j, K j).factorial : ℂ)))
      (Finset.sum_subtype (p := fun ℓ : Fin (∑ j, K j) → J => bulkProfile ℓ = K)
        (Finset.univ.filter (fun ℓ : Fin (∑ j, K j) → J => bulkProfile ℓ = K))
        (fun ℓ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun ℓ => weight (∑ j, K j) ℓ))
  have hsum_left := hbulk_eq I
  have hsum_right := hbulk_eq Ired
  have hone : ∀ ℓ : {ℓ : Fin m → J // bulkProfile ℓ = I},
      weight m ℓ.1 =
        weight mred (restrictTupleAt S ℓ.1 (hcard ℓ.1 ℓ.2)) *
          ∏ t ∈ S, pairing t ^ I t := by
    intro ℓ
    have h := one_list_divisor_factor deg i j k S hSeven Ac pairing hAc_div
      (m0 := m) (m0red := mred) ℓ.1 I ℓ.2 (hcard ℓ.1 ℓ.2)
    simpa only [weight, epsFun, w] using h
  have hsum_eq :
      (∑ ℓ : {ℓ : Fin m → J // bulkProfile ℓ = I}, weight m ℓ.1) =
        (∑ ℓ : {ℓ : Fin m → J // bulkProfile ℓ = I},
          weight mred (restrictTupleAt S ℓ.1 (hcard ℓ.1 ℓ.2))) *
          ∏ t ∈ S, pairing t ^ I t := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    exact hone ℓ
  have hSI := sum_interleavings S I Ired hIred_apply m mred rfl rfl hcard
    (fun lam : Fin mred → J => weight mred lam)
  let Sred : ℂ := ∑ lam : {lam : Fin mred → J // bulkProfile lam = Ired},
    weight mred lam.1
  let Prodp : ℂ := ∏ t ∈ S, pairing t ^ I t
  let Factp : ℂ := ∏ t ∈ S, ((I t).factorial : ℂ)
  have hfacM : (m.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  have hfacR : (mred.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero mred
  have hfactp : Factp ≠ 0 := by
    dsimp only [Factp]
    refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
    exact_mod_cast Nat.factorial_ne_zero (I t)
  have hSI' :
      (∑ ℓ : {ℓ : Fin m → J // bulkProfile ℓ = I},
          weight mred (restrictTupleAt S ℓ.1 (hcard ℓ.1 ℓ.2))) =
        ((m.factorial : ℂ) / ((mred.factorial : ℂ) * Factp)) * Sred := by
    dsimp only [Sred, Factp]
    exact hSI
  rw [hsum_left, hsum_right, hsum_eq, hSI']
  have hprod_div : (∏ t ∈ S, pairing t ^ I t / ((I t).factorial : ℂ)) =
      Prodp / Factp := by
    dsimp only [Prodp, Factp]
    exact Finset.prod_div_distrib (s := S)
      (f := fun t => pairing t ^ I t) (g := fun t => ((I t).factorial : ℂ))
  -- the remaining scalar identity
  have hscalar :
      (((m.factorial : ℂ) / ((mred.factorial : ℂ) * Factp)) * Sred * Prodp) /
          (m.factorial : ℂ) =
        (Sred / (mred.factorial : ℂ)) * (Prodp / Factp) := by
    field_simp [hfacM, hfacR, hfactp]
  rw [hprod_div]
  exact hscalar

end HodgeAtoms
