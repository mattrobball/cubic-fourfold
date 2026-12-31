module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w2.build
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.bihomogeneous_caps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor_public.inc_locallyOfFiniteType_aux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor_public.isOpenImmersion_away_chartInc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.generic_point
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.Data.Finsupp.Weight

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

lemma hNonzero1_aux
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let P5_std := (standardProjectiveO1 5).1
    let W55 := pullback P5_std.hom P5_std.hom
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := UopenP5.toScheme
    let openImmP5 : Inc ⟶ Prod := UopenP5.ι
    let structureInc : Inc ⟶ Spec (CommRingCat.of ℂ) :=
      openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5
    letI : Inc.Over (Spec (CommRingCat.of ℂ)) := ⟨structureInc⟩
    letI : LocallyOfFiniteType (Inc ↘ Spec (CommRingCat.of ℂ)) := inc_locallyOfFiniteType_aux
    letI : IsLocallyNoetherian Inc :=
      LocallyOfFiniteType.isLocallyNoetherian (Inc ↘ Spec (CommRingCat.of ℂ))
    let cmp := standardProjectiveComparison 5
    have hcmp : cmp.hom ≫ toBaseP5 = P5_std.hom := by
      have h1 : cmp.hom ≫ toBaseP5 = Proj.projToSpec (Fin 6) ℂ :=
        IsPullback.isoPullback_hom_fst _
      have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]
        rfl
      exact h1.trans hProj.symm
    let cmpW55 : W55 ⟶ Prod :=
      pullback.map P5_std.hom P5_std.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
        (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])
    letI : IsIso cmpW55 := cmpW55_isIso_aux
    let j : Inc ⟶ W55 := openImmP5 ≫ inv cmpW55
    let p₁ : Inc ⟶ P5_std.left := j ≫ pullback.fst P5_std.hom P5_std.hom
    let p₂ : Inc ⟶ P5_std.left := j ≫ pullback.snd P5_std.hom P5_std.hom
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    ∀ (I : Inc.IdealSheafData)
      (_hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0))
      (x₂ : Inc)
      (_hDimW₂ : Order.krullDim (cycleComponent Inc x₂) = ((8 : ℕ) : WithBot ℕ∞))
      (_hDimI : Order.krullDim I.subscheme ≤ (6 : WithBot ℕ∞))
      (_hW2Charts : ∀ (r s a b : Fin 6) (hab : a ≠ b),
        let R := Localization.Away (chartMinor r s a b)
        let f₃ : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff 3))
        let f₂ : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff 2))
        let g : Fin 5 → R := fun i =>
          algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
            (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
        (∀ (q : Spec (CommRingCat.of R)),
          chartInc r s a b q ∈ closure ({x₂} : Set Inc) ↔ f₃ ∈ q.asIdeal ∧ f₂ ∈ q.asIdeal) ∧
        (∀ (i : Fin 5),
          let Ri := Localization.Away (g i)
          let φi : Spec (CommRingCat.of Ri) ⟶ Inc :=
            Spec.map (CommRingCat.ofHom (algebraMap R Ri)) ≫ chartInc r s a b
          letI : IsOpenImmersion φi := isOpenImmersion_away_chartInc (g i)
          ∀ (hAff : IsAffineOpen φi.opensRange),
            let eΓ : Γ(Inc, φi.opensRange) →+* Ri :=
              (φi.appLE φi.opensRange ⊤ (fun q _ => ⟨q, rfl⟩) ≫ (Scheme.ΓSpecIso (.of Ri)).hom).hom
            ((Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₂}, isClosed_closure⟩).ideal
              ⟨φi.opensRange, hAff⟩).map eΓ =
              Ideal.span {algebraMap R Ri f₃, algebraMap R Ri f₂})),
      let W₂ := cycleComponent Inc x₂
      let ι₂ : W₂ ⟶ Inc := cycleComponentι Inc x₂
      ∃ (r₀ s₀ : Fin 6), Nonempty (((ι₂ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀ ⊓
          (ι₂ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀ : W₂.Opens)) ∧
          (letI : Algebra ℂ Γ(W₂, (ι₂ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀ ⊓ (ι₂ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀) :=
            ((W₂.presheaf.map (homOfLE le_top).op).hom.comp
              (((ι₂ ≫ (Inc ↘ Spec (CommRingCat.of ℂ))).app ⊤).hom.comp
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra
           MvPolynomial.aeval (Sum.elim
              (fun i => W₂.presheaf.map (homOfLE inf_le_left).op
                ((ι₂ ≫ p₁).app (ProjectiveSpace.U 5 ℂ r₀) (ProjectiveSpace.xDiv r₀ i)))
              (fun k => W₂.presheaf.map (homOfLE inf_le_right).op
                ((ι₂ ≫ p₂).app (ProjectiveSpace.U 5 ℂ s₀) (ProjectiveSpace.xDiv s₀ k)))) (coeff 1) ≠ 0) := by
  classical
  intro P5_std W55 P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5 structureInc cmp hcmp cmpW55
    j p₁ p₂ coeff I hI x₂ hDimW₂ hDimI hW2Charts W₂ ι₂
  letI : Inc.Over (Spec (CommRingCat.of ℂ)) := ⟨structureInc⟩
  haveI : LocallyOfFiniteType (Inc ↘ Spec (CommRingCat.of ℂ)) := inc_locallyOfFiniteType_aux
  haveI : IsLocallyNoetherian Inc :=
    LocallyOfFiniteType.isLocallyNoetherian (Inc ↘ Spec (CommRingCat.of ℂ))
  letI : W₂.Over (Spec (CommRingCat.of ℂ)) := ⟨ι₂ ≫ structureInc⟩
  haveI : LocallyOfFiniteType (W₂ ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType (ι₂ ≫ structureInc); infer_instance
  haveI : IsLocallyNoetherian W₂ := HodgeAtoms.Chow.isLocallyNoetherian_cycleComponent x₂
  have hc0 : coeff 0 = MvPolynomial.rename Sum.inl F := (coeff_formulas F hhom).2.1
  have hc3 : coeff 3 = MvPolynomial.rename Sum.inr F := (coeff_formulas F hhom).2.2.1
  have hc2 : coeff 2 = ∑ k : Fin 6, MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F) :=
    (coeff_formulas F hhom).2.2.2
  by_contra hAll0
  push_neg at hAll0
  obtain ⟨_, y₀, hyNe, hdNe, hyF, _, _, _⟩ := exists_smooth_cubic_generic_point F hF hhom hSmooth
  let c : Fin 6 → ℂ := fun k => MvPolynomial.eval y₀ (MvPolynomial.pderiv k F)
  let w₁ : Fin 6 → ℂ := fun k => if k = 0 then c 1 else if k = 1 then -c 0 else 0
  let w₂ : Fin 6 → ℂ := fun k => if k = 2 then c 3 else if k = 3 then -c 2 else 0
  have hw₁_tan : ∑ k : Fin 6, w₁ k * c k = 0 := by
    rw [Fin.sum_univ_six]; simp [w₁]; ring
  have hw₂_tan : ∑ k : Fin 6, w₂ k * c k = 0 := by
    rw [Fin.sum_univ_six]; simp [w₂]; ring
  let P3 : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
    (fun k => Polynomial.C (w₁ k) + Polynomial.C (w₂ k) * Polynomial.X) F
  obtain ⟨α, β, hαβ, hxF⟩ : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
      MvPolynomial.eval (fun k => α * w₁ k + β * w₂ k) F = 0 := by
    by_cases hdeg : P3.degree = 0
    · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
      have hR3 : MvPolynomial.eval w₂ F = 0 := by
        let c0 : ℂ := P3.coeff 0
        have hc0P : P3 = Polynomial.C c0 := Polynomial.eq_C_of_degree_eq_zero hdeg
        let R3 : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
          (fun k => Polynomial.C (w₁ k) * Polynomial.X + Polynomial.C (w₂ k)) F
        have hEqR : R3 = Polynomial.C c0 * Polynomial.X ^ 3 := by
          rw [← sub_eq_zero]; by_contra hne
          obtain ⟨t, ht0, htnr⟩ : ∃ t : ℂ, t ≠ 0 ∧
              t ∉ ((R3 - Polynomial.C c0 * Polynomial.X ^ 3).roots.toFinset : Set ℂ) := by
            obtain ⟨t, ht⟩ := (Set.infinite_univ.diff
              ((Finset.finite_toSet (R3 - Polynomial.C c0 * Polynomial.X ^ 3).roots.toFinset).union
                (Set.finite_singleton (0 : ℂ)))).nonempty
            exact ⟨t, fun h => ht.2 (Or.inr (Set.mem_singleton_iff.mpr h)), fun h => ht.2 (Or.inl h)⟩
          have hEvR : R3.eval t = MvPolynomial.eval (fun k => w₁ k * t + w₂ k) F := by
            dsimp only [R3]; rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
            have hId : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext; simp
            rw [hId]; change MvPolynomial.eval _ F = _; congr 2; funext k; simp
          have hEvP : P3.eval t⁻¹ = MvPolynomial.eval (fun k => w₁ k + w₂ k * t⁻¹) F := by
            dsimp only [P3]; rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
            have hId : (Polynomial.evalRingHom t⁻¹).comp Polynomial.C = RingHom.id ℂ := by ext; simp
            rw [hId]; change MvPolynomial.eval _ F = _; congr 2; funext k; simp
          have hSc : (fun k => w₁ k * t + w₂ k) = t • (fun k => w₁ k + w₂ k * t⁻¹) := by
            funext k; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [ht0]
          have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
          have hVal : (R3 - Polynomial.C c0 * Polynomial.X ^ 3).eval t = 0 := by
            rw [Polynomial.eval_sub, hEvR, hSc, hhomF.eval_smul, ← hEvP, hc0P,
              Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X, mul_comm, sub_self]
          exact htnr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hVal))
        have h0 := congrArg (Polynomial.eval 0) hEqR
        have hR0 : R3.eval 0 = MvPolynomial.eval w₂ F := by
          dsimp only [R3]; rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
          have hId : (Polynomial.evalRingHom (0 : ℂ)).comp Polynomial.C = RingHom.id ℂ := by ext; simp
          rw [hId]; change MvPolynomial.eval _ F = _; congr 2; funext k; simp
        rw [hR0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (by norm_num : 3 ≠ 0), mul_zero] at h0
        exact h0
      simpa using hR3
    · by_cases hP0 : P3 = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
        have h0 : P3.eval 0 = MvPolynomial.eval w₁ F := by
          dsimp only [P3]; rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
          have hId : (Polynomial.evalRingHom (0 : ℂ)).comp Polynomial.C = RingHom.id ℂ := by ext; simp
          rw [hId]; change MvPolynomial.eval _ F = _; congr 2; funext k; simp
        simpa [← h0, hP0] using (rfl : (0 : ℂ) = 0)
      · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P3 hdeg
        refine ⟨1, t, Or.inl one_ne_zero, ?_⟩
        have hEv : P3.eval t = MvPolynomial.eval (fun k => w₁ k + w₂ k * t) F := by
          dsimp only [P3]; rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
          have hId : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext; simp
          rw [hId]; change MvPolynomial.eval _ F = _; congr 2; funext k; simp
        have hEq : (fun k => (1 : ℂ) * w₁ k + t * w₂ k) = (fun k => w₁ k + w₂ k * t) := by
          funext k; ring
        rw [hEq, ← hEv]; exact ht
  let x : Fin 6 → ℂ := fun k => α * w₁ k + β * w₂ k
  have hx_tan : ∑ k : Fin 6, x k * c k = 0 := by
    have h : ∀ k : Fin 6, x k * c k = α * (w₁ k * c k) + β * (w₂ k * c k) := fun k => by
      dsimp only [x]; ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_tan, hw₂_tan, mul_zero, add_zero]
  have hx_ne : ∃ r : Fin 6, x r ≠ 0 := by
    rcases hαβ with hα | hβ
    · exact ⟨0, by simp [x, w₁, w₂, c, mul_ne_zero hα (hdNe 1)]⟩
    · exact ⟨2, by simp [x, w₁, w₂, c, mul_ne_zero hβ (hdNe 3)]⟩
  obtain ⟨r, hxr⟩ := hx_ne
  have hr4 : r ≠ 4 := fun h => by subst h; simp [x, w₁, w₂] at hxr
  have hMinR4 : x r * y₀ 4 - x 4 * y₀ r ≠ 0 := by
    have hx4 : x 4 = 0 := by simp [x, w₁, w₂]
    rw [hx4, zero_mul, sub_zero]
    exact mul_ne_zero hxr (hyNe 4)
  obtain ⟨φW2, hOpen, hComp, hRange, hDomS, hNoethS, hISet, -⟩ :=
    chartW2_build F hF hhom hSmooth I
      (fun r s a b hAff => (chartInc_properties F).2.2.2.2.2 I hI r s a b hAff)
      x₂ hW2Charts r 0 r 4 hr4 0
  let R := Localization.Away (chartMinor r 0 r 4)
  let g : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
    (dehomog2 r 0 (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove 0) F)))
  let Ri := Localization.Away g
  let fRi (k : Fin 4) : Ri :=
    algebraMap R Ri (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r 0 (coeff k)))
  let J2 : Ideal Ri := Ideal.span {fRi 3, fRi 2}
  let S := Ri ⧸ J2
  let evX : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (Sum.elim (fun m => x (r.succAbove m) / x r) (fun m => y₀ (Fin.succ m) / y₀ 0))
  have hevX_u : ∀ k, evX (uCoord r k) = x k / x r := fun k => by
    obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove r k
    · simp [evX, uCoord, Fin.insertNth_apply_same, div_self hxr]
    · simp [evX, uCoord, Fin.insertNth_apply_succAbove]
  have hevX_v : ∀ k, evX (vCoord 0 k) = y₀ k / y₀ 0 := fun k => by
    induction k using Fin.cases with
    | zero => simp [evX, vCoord, Fin.insertNth_apply_same, div_self (hyNe 0)]
    | succ m => simp [evX, vCoord, Fin.insertNth_apply_succAbove]
  have hEvMin : evX (chartMinor r 0 r 4) ≠ 0 := by
    dsimp only [chartMinor]; rw [map_sub, map_mul, map_mul, hevX_u, hevX_v, hevX_u, hevX_v]
    have hfac : x r / x r * (y₀ 4 / y₀ 0) - x 4 / x r * (y₀ r / y₀ 0) =
        (x r * y₀ 4 - x 4 * y₀ r) / (x r * y₀ 0) := by ring
    rw [hfac]; exact div_ne_zero hMinR4 (mul_ne_zero hxr (hyNe 0))
  let evR : R →+* ℂ := IsLocalization.Away.lift (chartMinor r 0 r 4) (isUnit_iff_ne_zero.mpr hEvMin)
  have hEvG : evR g ≠ 0 := by
    dsimp only [g, evR]; rw [IsLocalization.Away.lift_eq]
    have hComp' : evX.comp ((dehomog2 r 0).comp (MvPolynomial.rename Sum.inr)) =
        MvPolynomial.aeval (fun k => y₀ k / y₀ 0) := by
      apply MvPolynomial.algHom_ext; intro k; simp [dehomog2, hevX_v]
    change (evX.comp ((dehomog2 r 0).comp (MvPolynomial.rename Sum.inr))) _ ≠ 0
    rw [hComp']
    have hhomD : (MvPolynomial.pderiv (r.succAbove 0) F).IsHomogeneous 2 := by
      have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
      intro d hd; rw [MvPolynomial.coeff_pderiv] at hd
      have hd' : F.coeff (d + Finsupp.single (r.succAbove 0) 1) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hd; exact hd rfl
      have h3 := hhomF hd'
      have h1 : Finsupp.weight (1 : Fin 6 → ℕ) (Finsupp.single (r.succAbove 0) 1) = 1 := by
        simp [Finsupp.weight_apply]
      rw [map_add, h1] at h3; omega
    have hEq : (fun k => y₀ k / y₀ 0) = (y₀ 0)⁻¹ • y₀ := by funext k; simp [div_eq_inv_mul]
    change MvPolynomial.eval (fun k => y₀ k / y₀ 0) _ ≠ 0
    rw [hEq, hhomD.eval_smul]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hyNe 0))) (hdNe _)
  let evRi : Ri →+* ℂ := IsLocalization.Away.lift g (isUnit_iff_ne_zero.mpr hEvG)
  have hEvF3 : evRi (fRi 3) = 0 := by
    dsimp only [fRi, evRi, evR]; rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, hc3]
    have hComp' : evX.comp ((dehomog2 r 0).comp (MvPolynomial.rename Sum.inr)) =
        MvPolynomial.aeval (fun k => y₀ k / y₀ 0) := by
      apply MvPolynomial.algHom_ext; intro k; simp [dehomog2, hevX_v]
    change (evX.comp ((dehomog2 r 0).comp (MvPolynomial.rename Sum.inr))) F = 0
    rw [hComp']
    have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
    have hEq : (fun k => y₀ k / y₀ 0) = (y₀ 0)⁻¹ • y₀ := by funext k; simp [div_eq_inv_mul]
    change MvPolynomial.eval (fun k => y₀ k / y₀ 0) F = 0
    rw [hEq, hhomF.eval_smul, hyF, mul_zero]
  have hEvF2 : evRi (fRi 2) = 0 := by
    dsimp only [fRi, evRi, evR]; rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
      hc2, map_sum, map_sum]
    have hterm : ∀ k : Fin 6, evX (dehomog2 r 0 (MvPolynomial.X (Sum.inl k) *
        MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) =
        (x r)⁻¹ * (y₀ 0)⁻¹ ^ 2 * (x k * c k) := fun k => by
      rw [map_mul, map_mul]
      have hu : evX (dehomog2 r 0 (MvPolynomial.X (Sum.inl k))) = (x r)⁻¹ * x k := by
        rw [show dehomog2 r 0 (MvPolynomial.X (Sum.inl k)) = uCoord r k by simp [dehomog2],
          hevX_u k, div_eq_inv_mul, mul_comm]
      have hd : evX (dehomog2 r 0 (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) =
          (y₀ 0)⁻¹ ^ 2 * c k := by
        have hComp' : evX.comp ((dehomog2 r 0).comp (MvPolynomial.rename Sum.inr)) =
            MvPolynomial.aeval (fun m => y₀ m / y₀ 0) := by
          apply MvPolynomial.algHom_ext; intro m; simp [dehomog2, hevX_v]
        change (evX.comp ((dehomog2 r 0).comp (MvPolynomial.rename Sum.inr))) _ = _
        rw [hComp']
        have hhomD : (MvPolynomial.pderiv k F).IsHomogeneous 2 := by
          have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
          intro d hd; rw [MvPolynomial.coeff_pderiv] at hd
          have hd' : F.coeff (d + Finsupp.single k 1) ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hd; exact hd rfl
          have h3 := hhomF hd'
          have h1 : Finsupp.weight (1 : Fin 6 → ℕ) (Finsupp.single k 1) = 1 := by
            simp [Finsupp.weight_apply]
          rw [map_add, h1] at h3; omega
        have hEq : (fun m => y₀ m / y₀ 0) = (y₀ 0)⁻¹ • y₀ := by funext m; simp [div_eq_inv_mul]
        change MvPolynomial.eval (fun m => y₀ m / y₀ 0) _ = _
        rw [hEq, hhomD.eval_smul]
      rw [hu, hd]; ring
    rw [show (∑ k : Fin 6, evX.toRingHom ((dehomog2 r 0) (MvPolynomial.X (Sum.inl k) *
        MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F)))) =
        ∑ k : Fin 6, (x r)⁻¹ * (y₀ 0)⁻¹ ^ 2 * (x k * c k) from
      Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, hx_tan, mul_zero]
  have hEvF0 : evRi (fRi 0) = 0 := by
    dsimp only [fRi, evRi, evR]; rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, hc0]
    have hComp' : evX.comp ((dehomog2 r 0).comp (MvPolynomial.rename Sum.inl)) =
        MvPolynomial.aeval (fun k => x k / x r) := by
      apply MvPolynomial.algHom_ext; intro k; simp [dehomog2, hevX_u]
    change (evX.comp ((dehomog2 r 0).comp (MvPolynomial.rename Sum.inl))) F = 0
    rw [hComp']
    have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
    have hEq : (fun k => x k / x r) = (x r)⁻¹ • x := by funext k; simp [div_eq_inv_mul]
    change MvPolynomial.eval (fun k => x k / x r) F = 0
    rw [hEq, hhomF.eval_smul, hxF, mul_zero]
  let evS : S →+* ℂ := Ideal.Quotient.lift J2 evRi (by
    intro z hz
    have hle : J2 ≤ RingHom.ker evRi := Ideal.span_le.mpr (by
      rintro _ (rfl | rfl)
      · exact hEvF3
      · exact hEvF2)
    exact hle hz)
  let q_z : Spec (CommRingCat.of S) := Spec.map (CommRingCat.ofHom evS) ⟨⊥, Ideal.isPrime_bot⟩
  have hLeChart : ⊤ ≤ φW2 ⁻¹ᵁ ((ι₂ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓
      (ι₂ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ 0) := by
    intro q' _
    have hMem : ι₂ (φW2 q') ∈ (chartInc r 0 r 4).opensRange := by
      rw [← Scheme.Hom.comp_apply, hComp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact Set.mem_range_self _
    have hmem := (chartInc_properties F).2.2.1 r 0 r 4 hMem
    exact ⟨by show (ι₂ ≫ p₁) _ ∈ ProjectiveSpace.U 5 ℂ r; rw [Scheme.Hom.comp_apply]; exact hmem.1,
      by show (ι₂ ≫ p₂) _ ∈ ProjectiveSpace.U 5 ℂ 0; rw [Scheme.Hom.comp_apply]; exact hmem.2⟩
  have hF1Zero : Ideal.Quotient.mk J2 (fRi 1) = 0 := by
    have hEv1 := evalQ_pullback_chart F ι₂ r 0 r 4
      ((Ideal.Quotient.mk J2).comp (algebraMap R Ri)) φW2
      (by rw [hComp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]) (coeff 1) hLeChart
    have h0 := hAll0 r 0 ⟨⟨φW2 q_z, hLeChart (show q_z ∈ ⊤ from trivial)⟩⟩
    have hEv0' : (Scheme.ΓSpecIso (.of S)).hom (φW2.appLE _ ⊤ hLeChart 0) = Ideal.Quotient.mk J2 (fRi 1) :=
      (congrArg (fun v => (Scheme.ΓSpecIso (.of S)).hom (φW2.appLE _ ⊤ hLeChart v)) h0.symm).trans hEv1
    rw [map_zero, map_zero] at hEv0'
    exact hEv0'.symm
  have hf0_mem : Ideal.Quotient.mk J2 (fRi 0) ∈ q_z.asIdeal := by
    change evS (Ideal.Quotient.mk J2 (fRi 0)) ∈ (⊥ : Ideal ℂ)
    rw [Ideal.mem_bot]; exact hEvF0
  haveI : q_z.asIdeal.IsPrime := q_z.isPrime
  obtain ⟨pMin, hpMin, hpMin_le⟩ := Ideal.exists_minimalPrimes_le (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr hf0_mem))
  haveI : pMin.IsPrime := hpMin.1.1
  have hHtLe1 : pMin.height ≤ 1 := by
    haveI := hNoethS
    have h := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes
      (Ideal.span ({Ideal.Quotient.mk J2 (fRi 0)} : Set S)) pMin hpMin
    have hsr : Submodule.spanRank (Ideal.span ({Ideal.Quotient.mk J2 (fRi 0)} : Set S)) ≤ 1 := by
      simpa using Submodule.spanRank_span_le_card ({Ideal.Quotient.mk J2 (fRi 0)} : Set S)
    exact h.trans ((OrderHomClass.mono Cardinal.toENat hsr).trans (by simp))
  let wMin : W₂ := φW2 ⟨pMin, hpMin.1.1⟩
  have hwMinI : ι₂ wMin ∈ Set.range I.subschemeι := by
    rw [hISet ⟨pMin, hpMin.1.1⟩]
    exact ⟨hF1Zero ▸ zero_mem _, hpMin.1.2 (Ideal.subset_span rfl)⟩
  obtain ⟨ξI, hξI⟩ := hwMinI
  haveI : IsOpenImmersion φW2 := hOpen
  have hCohLe : Order.coheight wMin ≤ 1 := by
    let qMin : Spec (CommRingCat.of S) := ⟨pMin, hpMin.1.1⟩
    have hEq := coheight_eq_of_isOpenImmersion φW2 (x := qMin)
    have hH : pMin.height = Order.coheight qMin := idealHeight_eq_coheight (CommRingCat.of S) qMin
    change Order.coheight (φW2 qMin) ≤ 1
    rw [hEq, ← hH]
    exact hHtLe1
  have hDimSum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ wMin
  rw [Scheme.topologicalKrullDim_eq_orderKrullDim, hDimW₂] at hDimSum
  have hHt7 : (7 : WithBot ℕ∞) ≤ (Order.height wMin : WithBot ℕ∞) := by
    cases hC : Order.coheight wMin with
    | top => rw [hC] at hCohLe; exact absurd hCohLe (by decide)
    | coe c =>
      rw [hC] at hCohLe hDimSum
      have hc1 : c ≤ 1 := by exact_mod_cast hCohLe
      cases hH : Order.height wMin with
      | top => simp
      | coe h =>
        rw [hH] at hDimSum
        have hsum : c + h = 8 := by
          have : ((c + h : ℕ) : WithBot ℕ∞) = ((8 : ℕ) : WithBot ℕ∞) := by simpa using hDimSum
          exact_mod_cast this
        have h7 : 7 ≤ h := by omega
        exact WithBot.coe_le_coe.mpr (by exact_mod_cast h7)
  have hHtI : (Order.height ξI : WithBot ℕ∞) = (Order.height wMin : WithBot ℕ∞) := by
    rw [← Scheme.Hom.height_apply_eq_height I.subschemeι, hξI, Scheme.Hom.height_apply_eq_height ι₂]
  have hLeDimI : (Order.height ξI : WithBot ℕ∞) ≤ Order.krullDim I.subscheme :=
    Order.height_le_krullDim ξI
  rw [hHtI] at hLeDimI
  exact not_le_of_gt (by decide : (6 : WithBot ℕ∞) < 7) (hHt7.trans (hLeDimI.trans hDimI))

lemma chartZ_build
    {Inc : Scheme.{0}} {Ri : Type} [CommRing Ri]
    (φi : Spec (CommRingCat.of Ri) ⟶ Inc) [IsOpenImmersion φi]
    (J2 : Ideal Ri) (x₂ : Inc)
    (φW2 : Spec (CommRingCat.of (Ri ⧸ J2)) ⟶ cycleComponent Inc x₂)
    (hComp : φW2 ≫ cycleComponentι Inc x₂ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2)) ≫ φi)
    (qw : Spec (CommRingCat.of (Ri ⧸ J2))) :
    ∃ (φZ : Spec (CommRingCat.of ((Ri ⧸ J2) ⧸ qw.asIdeal)) ⟶
        cycleComponent Inc (cycleComponentι Inc x₂ (φW2 qw)))
      (hOpenZ : IsOpenImmersion φZ),
      φZ ≫ cycleComponentι Inc (cycleComponentι Inc x₂ (φW2 qw)) =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk qw.asIdeal)) ≫ φW2 ≫ cycleComponentι Inc x₂ ∧
      (haveI : IsOpenImmersion φZ := hOpenZ
       φZ.opensRange = (cycleComponentι Inc (cycleComponentι Inc x₂ (φW2 qw))) ⁻¹ᵁ φi.opensRange) := by
  let S := Ri ⧸ J2
  let ι₂ := cycleComponentι Inc x₂
  let qRi : Spec (CommRingCat.of Ri) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J2)) qw
  have hPt : ι₂ (φW2 qw) = φi qRi :=
    (Scheme.Hom.comp_apply φW2 ι₂ qw).symm.trans
      ((congrArg (fun f => f qw) hComp).trans (Scheme.Hom.comp_apply _ φi qw))
  obtain ⟨φZ0, hOpen0, hComp0, hRange0⟩ := cycleComponent_chart φi qRi
  have hKer : RingHom.ker ((Ideal.Quotient.mk qw.asIdeal).comp (Ideal.Quotient.mk J2)) = qRi.asIdeal := by
    ext x; change Ideal.Quotient.mk qw.asIdeal (Ideal.Quotient.mk J2 x) = 0 ↔ Ideal.Quotient.mk J2 x ∈ qw.asIdeal
    exact Ideal.Quotient.eq_zero_iff_mem
  have hSurj : Function.Surjective ((Ideal.Quotient.mk qw.asIdeal).comp (Ideal.Quotient.mk J2)) :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let eQ : (Ri ⧸ qRi.asIdeal) ≃+* (S ⧸ qw.asIdeal) :=
    (Ideal.quotientEquivAlgOfEq ℤ hKer.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hSurj)
  let φZ : Spec (CommRingCat.of (S ⧸ qw.asIdeal)) ⟶ cycleComponent Inc (ι₂ (φW2 qw)) :=
    Spec.map (CommRingCat.ofHom eQ.toRingHom) ≫ φZ0 ≫
      (eqToIso (by rw [hPt] : cycleComponent Inc (φi qRi) = cycleComponent Inc (ι₂ (φW2 qw)))).hom
  haveI : IsIso (Spec.map (CommRingCat.ofHom eQ.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map eQ.toCommRingCatIso.hom))
  haveI : IsOpenImmersion φZ0 := hOpen0
  refine ⟨φZ, inferInstance, ?_, ?_⟩
  · dsimp only [φZ]
    have hEqι : (eqToIso (by rw [hPt] : cycleComponent Inc (φi qRi) = cycleComponent Inc (ι₂ (φW2 qw)))).hom ≫
        cycleComponentι Inc (ι₂ (φW2 qw)) = cycleComponentι Inc (φi qRi) := by
      generalize hPt' : ι₂ (φW2 qw) = y at hPt ⊢; subst hPt; simp
    rw [Category.assoc, Category.assoc, hEqι, hComp0, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hComp, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
  · dsimp only [φZ]
    generalize hPt' : ι₂ (φW2 qw) = y at hPt ⊢
    subst hPt
    simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
    apply TopologicalSpace.Opens.ext
    ext z
    change z ∈ Set.range (Spec.map (CommRingCat.ofHom eQ.toRingHom) ≫ φZ0) ↔
      z ∈ (cycleComponentι Inc (φi qRi)) ⁻¹ᵁ φi.opensRange
    rw [← hRange0]
    change z ∈ Set.range (Spec.map (CommRingCat.ofHom eQ.toRingHom) ≫ φZ0) ↔ z ∈ Set.range φZ0
    constructor
    · rintro ⟨a', rfl⟩; exact ⟨Spec.map (CommRingCat.ofHom eQ.toRingHom) a', by rw [Scheme.Hom.comp_apply]⟩
    · rintro ⟨a', rfl⟩
      refine ⟨Spec.map (CommRingCat.ofHom eQ.symm.toRingHom) a', ?_⟩
      rw [Scheme.Hom.comp_apply]
      congr 1
      rw [← Scheme.Hom.comp_apply, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hid : eQ.symm.toRingHom.comp eQ.toRingHom = RingHom.id _ := by ext x; simp
      rw [hid, CommRingCat.ofHom_id, Spec.map_id]; rfl

lemma enat_eq_of_withBot_add {a : ℕ∞} {b c : ℕ} (hbc : b ≤ c)
    (h : (a : WithBot ℕ∞) + (b : WithBot ℕ∞) = (c : WithBot ℕ∞)) :
    a = ((c - b : ℕ) : ℕ∞) := by
  cases a with
  | top =>
    have hTop : ((⊤ : ℕ∞) : WithBot ℕ∞) + ((b : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
      rw [← WithBot.coe_add, top_add]
    change ((⊤ : ℕ∞) : WithBot ℕ∞) + ((b : ℕ∞) : WithBot ℕ∞) = ((c : ℕ∞) : WithBot ℕ∞) at h
    rw [hTop] at h
    exact absurd (WithBot.coe_injective h) (ENat.top_ne_natCast c)
  | coe n =>
    have hsum : n + b = c := by
      have : ((n + b : ℕ) : WithBot ℕ∞) = ((c : ℕ) : WithBot ℕ∞) := by simpa using h
      exact_mod_cast this
    have : n = c - b := by omega
    rw [this]

end HodgeAtoms.IncidenceChowClass

end
