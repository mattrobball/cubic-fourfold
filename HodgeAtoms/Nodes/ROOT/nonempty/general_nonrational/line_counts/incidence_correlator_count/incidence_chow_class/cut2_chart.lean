module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.cut2_chart.loc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.bihomogeneous_caps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor.prime
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w55.comp_public.chartW55
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.restrict_alpha_caps.dehomog
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.Localization.Away.Basic

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Pure commutative-algebra helper for `cut2_on_Inc`: on a Type 1 chart `Spec (Localization.Away g_i)`
of `W₁`, the image of `f₂` either becomes a unit or generates a prime ideal. -/
lemma cut2_chart_prime
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom)
    (r s a b : Fin 6) (hab : a ≠ b) (i : Fin 5) :
    let coeff (k : Fin 4) : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ :=
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun m => Polynomial.C (MvPolynomial.X (Sum.inl m)) +
          Polynomial.C (MvPolynomial.X (Sum.inr m)) * Polynomial.X) F).coeff k.1
    let R1 := Localization.Away (chartMinor r s a b)
    let f₃R : R1 := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 (dehomog2 r s (coeff 3))
    let Q1 := R1 ⧸ Ideal.span {f₃R}
    let gQ : Q1 := Ideal.Quotient.mk (Ideal.span {f₃R})
      (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F))))
    let f₂Q : Q1 := Ideal.Quotient.mk (Ideal.span {f₃R})
      (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 (dehomog2 r s (coeff 2)))
    let R2 := Localization.Away gQ
    let f2 : R2 := algebraMap Q1 R2 f₂Q
    IsDomain Q1 → gQ ≠ 0 →
      IsUnit f2 ∨ (Ideal.span ({f2} : Set R2)).IsPrime := by
  classical
  intro coeff R1 f₃R Q1 gQ f₂Q R2 f2 hDomQ1 hgQ_ne
  haveI : IsDomain Q1 := hDomQ1
  have hc3 : coeff 3 = MvPolynomial.rename Sum.inr F := (coeff_formulas F hhom).2.2.1
  have hc2 : coeff 2 = ∑ k : Fin 6, MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F) :=
    (coeff_formulas F hhom).2.2.2
  obtain ⟨x₀, y₀, hyNe, hdNe, hyF, _, hxNe, hMinNe⟩ :=
    exists_smooth_cubic_generic_point F hF hhom hSmooth
  let ev0 : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (Sum.elim (fun m => x₀ (r.succAbove m) / x₀ r) (fun m => y₀ (s.succAbove m) / y₀ s))
  have hev0_u : ∀ k, ev0 (uCoord r k) = x₀ k / x₀ r := fun k => by
    obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove r k
    · simp [ev0, uCoord, Fin.insertNth_apply_same, div_self (hxNe k)]
    · simp [ev0, uCoord, Fin.insertNth_apply_succAbove]
  have hev0_v : ∀ k, ev0 (vCoord s k) = y₀ k / y₀ s := fun k => by
    obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove s k
    · simp [ev0, vCoord, Fin.insertNth_apply_same, div_self (hyNe k)]
    · simp [ev0, vCoord, Fin.insertNth_apply_succAbove]
  have hMinNe0 : chartMinor r s a b ≠ 0 := fun h => by
    have h1 : ev0 (chartMinor r s a b) = (x₀ a * y₀ b - x₀ b * y₀ a) / (x₀ r * y₀ s) := by
      dsimp only [chartMinor]; rw [map_sub, map_mul, map_mul, hev0_u, hev0_v, hev0_u, hev0_v]; ring
    rw [h, map_zero] at h1
    exact div_ne_zero (hMinNe a b hab) (mul_ne_zero (hxNe r) (hyNe s)) h1.symm
  have hev0_f3 : ev0 (dehomog2 r s (coeff 3)) = 0 := by
    rw [hc3]
    have hComp : ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) =
        MvPolynomial.aeval (fun k => y₀ k / y₀ s) := by
      apply MvPolynomial.algHom_ext; intro k; simp [dehomog2, hev0_v]
    change (ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr))) F = 0
    rw [hComp]
    have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
    have hEq : (fun k => y₀ k / y₀ s) = (y₀ s)⁻¹ • y₀ := by funext k; simp [div_eq_inv_mul]
    change MvPolynomial.eval (fun k => y₀ k / y₀ s) F = 0
    rw [hEq, hhomF.eval_smul, hyF, mul_zero]
  have hev0_g : ∀ m : Fin 6, ev0 (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv m F))) ≠ 0 := by
    intro m
    have hComp : ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) =
        MvPolynomial.aeval (fun k => y₀ k / y₀ s) := by
      apply MvPolynomial.algHom_ext; intro k; simp [dehomog2, hev0_v]
    change (ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr))) (MvPolynomial.pderiv m F) ≠ 0
    rw [hComp]
    have hhomD : (MvPolynomial.pderiv m F).IsHomogeneous 2 := by
      have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
      intro d hd; rw [MvPolynomial.coeff_pderiv] at hd
      have hd' : F.coeff (d + Finsupp.single m 1) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hd; exact hd rfl
      have h3 := hhomF hd'
      have h1 : Finsupp.weight (1 : Fin 6 → ℕ) (Finsupp.single m 1) = 1 := by simp [Finsupp.weight_apply]
      rw [map_add, h1] at h3; omega
    have hEq : (fun k => y₀ k / y₀ s) = (y₀ s)⁻¹ • y₀ := by funext k; simp [div_eq_inv_mul]
    change MvPolynomial.eval (fun k => y₀ k / y₀ s) (MvPolynomial.pderiv m F) ≠ 0
    rw [hEq, hhomD.eval_smul]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hyNe s))) (hdNe m)
  have hPrimeAs : (Ideal.span (Set.singleton (MvPolynomial.aeval
      (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) F))).IsPrime :=
    (cubic_chart_dehomog_prime_and_jacobian F hF hhom hSmooth s).1
  let A_s := MvPolynomial (Fin 5) ℂ ⧸ Ideal.span (Set.singleton (MvPolynomial.aeval
      (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) F))
  haveI : IsDomain A_s := Ideal.Quotient.isDomain _
  let gAs (m : Fin 6) : A_s := Ideal.Quotient.mk _
    (MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X)
      (MvPolynomial.pderiv m F))
  have hgAs_ne : ∀ m : Fin 6, gAs m ≠ 0 := fun m h0 => by
    let evY : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval (fun j' => y₀ (s.succAbove j') / y₀ s)
    let evAs : A_s →+* ℂ := Ideal.Quotient.lift _ evY.toRingHom (by
      intro a ha; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul]
      have hEq : evY (MvPolynomial.aeval (Fin.insertNth s 1 MvPolynomial.X) F) = 0 := by
        have h1 := hev0_f3
        rw [hc3] at h1
        convert h1 using 1
        change (evY.comp (MvPolynomial.aeval _)) F = (ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr))) F
        congr 1; apply MvPolynomial.algHom_ext; intro k
        obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove s k
        · simp [evY, ev0, dehomog2, vCoord, Fin.insertNth_apply_same]
        · simp [evY, ev0, dehomog2, vCoord, Fin.insertNth_apply_succAbove]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hEq, zero_mul])
    have h1 := congrArg evAs h0
    rw [map_zero] at h1
    apply hev0_g m; convert h1 using 1
    change (ev0.comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr))) (MvPolynomial.pderiv m F) =
      (evY.comp (MvPolynomial.aeval _)) (MvPolynomial.pderiv m F)
    congr 1; apply MvPolynomial.algHom_ext; intro k
    obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove s k
    · simp [evY, ev0, dehomog2, vCoord, Fin.insertNth_apply_same]
    · simp [evY, ev0, dehomog2, vCoord, Fin.insertNth_apply_succAbove]
  let B := Localization.Away (gAs (r.succAbove i))
  haveI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B
    (M := Submonoid.powers (gAs (r.succAbove i))) (by
      rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (hgAs_ne _)))
  let linRest : MvPolynomial (Fin 5) B :=
    MvPolynomial.C (algebraMap A_s B (gAs r)) +
      ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (algebraMap A_s B (gAs (r.succAbove j))) * MvPolynomial.X j
  have hRestIndep : ∀ d ∈ linRest.support, d i = 0 := by
    intro d hd
    have hNot : d i ≠ 0 → linRest.coeff d = 0 := fun hdi => by
      dsimp only [linRest]
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
      have hdNe0 : d ≠ 0 := fun h => hdi (by rw [h]; rfl)
      rw [if_neg hdNe0.symm, zero_add]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg]
      · ring
      · intro h; rw [← h, Finsupp.single_eq_of_ne hji.symm] at hdi; exact hdi rfl
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hd) (hNot hne)
  let linB : MvPolynomial (Fin 5) B :=
    MvPolynomial.C (algebraMap A_s B (gAs (r.succAbove i))) * MvPolynomial.X i + linRest
  have hLinPrime : (Ideal.span ({linB} : Set (MvPolynomial (Fin 5) B))).IsPrime :=
    isPrime_span_linear_mvPoly i (algebraMap A_s B (gAs (r.succAbove i)))
      (IsLocalization.Away.algebraMap_isUnit _) linRest hRestIndep
  let toQ1 : A_s →+* Q1 :=
    Ideal.Quotient.lift _
      ((Ideal.Quotient.mk (Ideal.span {f₃R})).comp
        ((algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1).comp (MvPolynomial.rename Sum.inr).toRingHom))
      (by
        intro a ha; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
        rw [map_mul]
        have hRen : MvPolynomial.rename Sum.inr
            (MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) F) =
            dehomog2 r s (coeff 3) := by
          rw [hc3]
          change ((MvPolynomial.rename Sum.inr).comp (MvPolynomial.aeval _)) F =
            ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) F
          congr 1; apply MvPolynomial.algHom_ext; intro k
          obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove s k
          · simp [dehomog2, vCoord, Fin.insertNth_apply_same]
          · simp [dehomog2, vCoord, Fin.insertNth_apply_succAbove]
        rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hRen]
        have h0 : Ideal.Quotient.mk (Ideal.span {f₃R}) f₃R = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        change Ideal.Quotient.mk (Ideal.span {f₃R}) f₃R * _ = 0
        rw [h0, zero_mul])
  have hToQ1_g : ∀ m : Fin 6, toQ1 (gAs m) =
      Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv m F)))) := by
    intro m
    dsimp only [toQ1, gAs]
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    congr 2
    change ((MvPolynomial.rename Sum.inr).comp (MvPolynomial.aeval _)) (MvPolynomial.pderiv m F) =
      ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) (MvPolynomial.pderiv m F)
    congr 1; apply MvPolynomial.algHom_ext; intro k
    obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove s k
    · simp [dehomog2, vCoord, Fin.insertNth_apply_same]
    · simp [dehomog2, vCoord, Fin.insertNth_apply_succAbove]
  let toR2_B : B →+* R2 :=
    IsLocalization.Away.lift (gAs (r.succAbove i)) (by
      change IsUnit ((algebraMap Q1 R2).comp toQ1 (gAs (r.succAbove i)))
      rw [RingHom.comp_apply, hToQ1_g]
      exact IsLocalization.Away.algebraMap_isUnit gQ)
  let ψB : MvPolynomial (Fin 5) B →+* R2 :=
    MvPolynomial.eval₂Hom toR2_B (fun j => algebraMap Q1 R2
      (Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 (MvPolynomial.X (Sum.inl j)))))
  have hψB_lin : ψB linB = f2 := by
    dsimp only [linB, linRest, f2, f₂Q]
    rw [hc2, map_sum, map_sum, map_sum, map_sum,
      Fin.sum_univ_succAbove _ r, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [ψB, map_add, map_mul, map_sum, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    have hTerm : ∀ m : Fin 6, toR2_B (algebraMap A_s B (gAs m)) =
        algebraMap Q1 R2 (Ideal.Quotient.mk _
          (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1
            (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv m F))))) := fun m => by
      dsimp only [toR2_B]; rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, hToQ1_g m]
    simp_rw [hTerm]
    have hR : dehomog2 r s (MvPolynomial.X (Sum.inl r)) = 1 := by
      simp [dehomog2, uCoord, Fin.insertNth_apply_same]
    have hSucc : ∀ j : Fin 5,
        dehomog2 r s (MvPolynomial.X (Sum.inl (r.succAbove j))) = MvPolynomial.X (Sum.inl j) := fun j => by
      simp [dehomog2, uCoord, Fin.insertNth_apply_succAbove]
    rw [hR, map_one, map_one, map_one, one_mul]
    simp_rw [hSucc]
    have hAdd : ∀ x y z : R2, x + (y + z) = y + (x + z) := fun x y z => by ring
    rw [hAdd]; congr 1; congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  let minorB : MvPolynomial (Fin 5) B :=
    (MvPolynomial.map ((algebraMap A_s B).comp (Ideal.Quotient.mk _)))
      (MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) (chartMinor r s a b))
  letI : Algebra (MvPolynomial (Fin 5) B) R2 := ψB.toAlgebra
  have htoR2 : ∀ p : MvPolynomial (Fin 5) ℂ,
      toR2_B (algebraMap A_s B (Ideal.Quotient.mk _ p)) =
        algebraMap Q1 R2 (Ideal.Quotient.mk (Ideal.span {f₃R})
          (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 (MvPolynomial.rename Sum.inr p))) := fun p => by
    dsimp only [toR2_B]
    rw [IsLocalization.Away.lift_eq, RingHom.comp_apply]
    dsimp only [toQ1]
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hIsLoc : IsLocalization.Away minorB R2 :=
    cut2_chart_isLoc F hF hhom hSmooth r s a b hab i hDomQ1 hgQ_ne toR2_B htoR2
  by_cases hm : minorB ∈ Ideal.span ({linB} : Set (MvPolynomial (Fin 5) B))
  · left
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hm
    have hUnit : IsUnit (ψB minorB) := IsLocalization.Away.algebraMap_isUnit (S := R2) minorB
    rw [hq, map_mul, hψB_lin] at hUnit
    exact isUnit_of_mul_isUnit_left hUnit
  · right
    have hDisj : Disjoint (Submonoid.powers minorB : Set (MvPolynomial (Fin 5) B))
        ((Ideal.span ({linB} : Set (MvPolynomial (Fin 5) B)) : Ideal (MvPolynomial (Fin 5) B)) :
          Set (MvPolynomial (Fin 5) B)) := by
      rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ hmem
      exact hm (hLinPrime.mem_of_pow_mem n hmem)
    have hMap := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers minorB) R2 _ hLinPrime hDisj
    rwa [Ideal.map_span, Set.image_singleton,
      show algebraMap (MvPolynomial (Fin 5) B) R2 linB = f2 from hψB_lin] at hMap

lemma cut2_comap_span_eq {R : Type} [CommRing R] (f₃ f₂ g : R)
    (hDom : IsDomain (R ⧸ Ideal.span ({f₃} : Set R)))
    (hg : Ideal.Quotient.mk (Ideal.span ({f₃} : Set R)) g ≠ 0) :
    let Q := R ⧸ Ideal.span ({f₃} : Set R)
    let gQ : Q := Ideal.Quotient.mk (Ideal.span ({f₃} : Set R)) g
    let f₂Q : Q := Ideal.Quotient.mk (Ideal.span ({f₃} : Set R)) f₂
    let Ri := Localization.Away g
    let R2 := Localization.Away gQ
    let toR2 : Ri →+* R2 :=
      IsLocalization.Away.lift g
        (g := (algebraMap Q R2).comp (Ideal.Quotient.mk (Ideal.span ({f₃} : Set R)))) (by
        change IsUnit ((algebraMap Q R2).comp (Ideal.Quotient.mk (Ideal.span {f₃})) g)
        exact IsLocalization.Away.algebraMap_isUnit gQ)
    (Ideal.span ({algebraMap Q R2 f₂Q} : Set R2)).comap toR2 =
      Ideal.span {algebraMap R Ri f₃, algebraMap R Ri f₂} := by
  intro Q gQ f₂Q Ri R2 toR2
  haveI : IsDomain Q := hDom
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨a', ⟨_, n, rfl⟩⟩, ha'⟩ := IsLocalization.surj (Submonoid.powers g) z
    dsimp only at ha'
    have hIn : algebraMap Q R2 (Ideal.Quotient.mk (Ideal.span {f₃}) a') ∈
        Ideal.span ({algebraMap Q R2 f₂Q} : Set R2) := by
      have h1 : toR2 (z * algebraMap R Ri (g ^ n)) ∈ Ideal.span ({algebraMap Q R2 f₂Q} : Set R2) := by
        rw [map_mul]; exact Ideal.mul_mem_right _ _ hz
      have h2 : toR2 (z * algebraMap R Ri (g ^ n)) =
          algebraMap Q R2 (Ideal.Quotient.mk (Ideal.span {f₃}) a') := by
        rw [ha']
        change toR2 (algebraMap R Ri a') = _
        exact IsLocalization.Away.lift_eq g _ a'
      rwa [h2] at h1
    obtain ⟨q2, hq2⟩ := Ideal.mem_span_singleton.mp hIn
    obtain ⟨⟨b', ⟨_, m, rfl⟩⟩, hb'⟩ := IsLocalization.surj (Submonoid.powers gQ) q2
    dsimp only at hb'
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective b'
    have hEqQ : algebraMap Q R2 (Ideal.Quotient.mk (Ideal.span {f₃}) (a' * g ^ m)) =
        algebraMap Q R2 (Ideal.Quotient.mk (Ideal.span {f₃}) (f₂ * c')) := by
      rw [map_mul, map_pow, map_mul, map_mul, hq2, mul_assoc]
      have hq2' : q2 * algebraMap Q R2 (gQ ^ m) =
          algebraMap Q R2 (Ideal.Quotient.mk (Ideal.span {f₃}) c') := by
        simpa [map_pow] using hb'
      rw [hq2', ← map_mul]
    have hEqQ1 : Ideal.Quotient.mk (Ideal.span {f₃}) (a' * g ^ m) =
        Ideal.Quotient.mk (Ideal.span {f₃}) (f₂ * c') := by
      obtain ⟨⟨c, k', rfl⟩, hc⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers gQ) R2).mp hEqQ
      exact mul_left_cancel₀ (pow_ne_zero k' hg) hc
    obtain ⟨d', hd'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hEqQ1)
    have heq : a' * g ^ m = f₃ * d' + f₂ * c' := by
      have hsub : a' * g ^ m - f₂ * c' = f₃ * d' := hd'
      exact eq_add_of_sub_eq hsub
    have hMem1 : algebraMap R Ri (a' * g ^ m) ∈ Ideal.span {algebraMap R Ri f₃, algebraMap R Ri f₂} := by
      rw [heq, map_add, map_mul, map_mul]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hEqZ : z * (algebraMap R Ri g) ^ (n + m) = algebraMap R Ri (a' * g ^ m) := by
      rw [pow_add, ← mul_assoc, ← map_pow, ha', map_mul, map_pow]
    rw [← hEqZ] at hMem1
    have hUnit : IsUnit ((algebraMap R Ri g) ^ (n + m)) :=
      (IsLocalization.Away.algebraMap_isUnit g).pow (n + m)
    obtain ⟨u, hu⟩ := hUnit
    have hzEq : z = (z * (algebraMap R Ri g) ^ (n + m)) * ((u⁻¹ : Riˣ) : Ri) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [hzEq]
    exact Ideal.mul_mem_right _ _ hMem1
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · change toR2 (algebraMap R Ri f₃) ∈ Ideal.span ({algebraMap Q R2 f₂Q} : Set R2)
      rw [IsLocalization.Away.lift_eq]
      change algebraMap Q R2 (Ideal.Quotient.mk (Ideal.span {f₃}) f₃) ∈ _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]; exact zero_mem _
    · change toR2 (algebraMap R Ri f₂) ∈ Ideal.span ({algebraMap Q R2 f₂Q} : Set R2)
      rw [IsLocalization.Away.lift_eq]
      exact Ideal.subset_span rfl

lemma vanishingIdeal_closure_singleton_of_prime_chart
    {X : Scheme.{0}} {R : Type} [CommRing R] (φ : Spec (CommRingCat.of R) ⟶ X)
    [IsOpenImmersion φ] (hAff : IsAffineOpen φ.opensRange)
    {x : X} (p : Spec (CommRingCat.of R)) (hp : φ p = x) :
    let eΓ : Γ(X, φ.opensRange) →+* R :=
      (φ.appLE φ.opensRange ⊤ (fun q _ => ⟨q, rfl⟩) ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
    ((Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).ideal
      ⟨φ.opensRange, hAff⟩).map eΓ = p.asIdeal := by
  subst hp
  exact openImmersion_vanishingIdeal_closure_singleton φ hAff p (fun q _ => ⟨q, rfl⟩)

lemma spec_ord_eq_zero_of_notMem {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (q : Spec (CommRingCat.of R)) (f : R) (hf : f ∉ q.asIdeal) :
    (Spec (CommRingCat.of R)).ord
      ((Spec (CommRingCat.of R)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv f)) q = 0 := by
  by_cases hCoh : Order.coheight q = 1
  · haveI : q.asIdeal.IsPrime := q.isPrime
    let S := Spec (CommRingCat.of R)
    have hUnit : IsUnit ((Spec.stalkIso (.of R) q).inv
        (algebraMap R (Localization.AtPrime q.asIdeal) f)) :=
      (IsLocalization.map_units (Localization.AtPrime q.asIdeal) (⟨f, hf⟩ : q.asIdeal.primeCompl)).map
        (Spec.stalkIso (.of R) q).inv.hom
    have hAlg : S.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv f) =
        algebraMap (S.presheaf.stalk q) S.functionField
          ((Spec.stalkIso (.of R) q).inv (algebraMap R (Localization.AtPrime q.asIdeal) f)) := by
      haveI : Nonempty (⊤ : S.Opens) := ⟨⟨q, trivial⟩⟩
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := S) (U := ⊤) (x := q) (by trivial : q ∈ (⊤ : S.Opens))]
      congr 1
      exact (congrArg (fun ψ => ψ f) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of R) (x := q))).symm
    rw [hAlg, TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff hCoh (specializes_refl q)
      hUnit.ne_zero]
    simpa [TopCat.Presheaf.stalkSpecializes_refl, IsLocalRing.mem_maximalIdeal] using hUnit
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hCoh _

lemma exists_pderiv_notMem_of_f3_f2
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom)
    (r s a b : Fin 6)
    {T : Type} [CommRing T] (φ : Localization.Away (chartMinor r s a b) →+* T)
    (P : Ideal T) (hP : P.IsPrime)
    (hf3 : φ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a b))
      (dehomog2 r s (MvPolynomial.rename Sum.inr F))) ∈ P)
    (hf2 : φ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a b))
      (dehomog2 r s (∑ k : Fin 6, MvPolynomial.X (Sum.inl k) *
        MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F)))) ∈ P) :
    ∃ i : Fin 5,
      φ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a b))
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))) ∉ P := by
  classical
  by_contra hAll; push_neg at hAll
  let R := Localization.Away (chartMinor r s a b)
  let ψ : MvPolynomial (Fin 5) ℂ →+* T :=
    φ.comp ((algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R).comp (MvPolynomial.rename Sum.inr).toRingHom)
  have hJac := (cubic_chart_dehomog_prime_and_jacobian F hF hhom hSmooth s).2
  have hSpanLe : (Ideal.span (insert
      (MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) F)
      (Set.range (fun m : Fin 6 =>
        MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X)
          (MvPolynomial.pderiv m F))))).map ψ ≤ P := by
    rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨p, hp, rfl⟩
    have hRen : ∀ G : MvPolynomial (Fin 6) ℂ,
        MvPolynomial.rename Sum.inr (MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) G) =
          dehomog2 r s (MvPolynomial.rename Sum.inr G) := fun G => by
      change ((MvPolynomial.rename Sum.inr).comp (MvPolynomial.aeval _)) G =
        ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) G
      congr 1; apply MvPolynomial.algHom_ext; intro m
      obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove s m
      · simp [dehomog2, vCoord, Fin.insertNth_apply_same]
      · simp [dehomog2, vCoord, Fin.insertNth_apply_succAbove]
    rcases hp with rfl | ⟨m, rfl⟩
    · dsimp only [ψ]
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hRen F]
      exact hf3
    · dsimp only [ψ]
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        hRen (MvPolynomial.pderiv m F)]
      obtain hmr | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove r m
      · rw [hmr]
        have hf2_exp : φ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
            (dehomog2 r s (∑ k : Fin 6, MvPolynomial.X (Sum.inl k) *
              MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F)))) =
            φ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
              (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv r F)))) +
            ∑ i : Fin 5, φ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (MvPolynomial.X (Sum.inl i))) *
              φ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
                (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))) := by
          rw [map_sum, map_sum, map_sum, Fin.sum_univ_succAbove _ r]
          congr 1
          · simp [dehomog2, uCoord, Fin.insertNth_apply_same]
          · refine Finset.sum_congr rfl fun i _ => by simp [dehomog2, uCoord, Fin.insertNth_apply_succAbove]
        have hSumMem : ∑ i : Fin 5, φ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (MvPolynomial.X (Sum.inl i))) *
              φ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
                (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))) ∈ P :=
          Ideal.sum_mem P fun i _ => Ideal.mul_mem_left P _ (hAll i)
        have hSub := Ideal.sub_mem P (hf2_exp ▸ hf2) hSumMem
        rwa [add_sub_cancel_right] at hSub
      · exact hAll i
  rw [hJac, Ideal.map_top] at hSpanLe
  exact hP.ne_top (top_unique hSpanLe)

end HodgeAtoms.IncidenceChowClass

end
