module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.cut2_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.bihomogeneous_caps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.bihomogeneous_caps.poly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor.prime
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor_public.inc_locallyOfFiniteType_aux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_divisor_public.isOpenImmersion_away_chartInc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.cut1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.generic_point
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Cut 2 on `Inc`, the ambient complement of the diagonal in `P⁵ × P⁵` (not the
two-pointed line incidence scheme of `X`): capping `[x₁]_9` with
`c₁(L₁) + 2 • c₁(L₂)` (corresponding to `coeff 2`, the tangent-hyperplane expression
`∑ k, X (Sum.inl k) * rename Sum.inr (pderiv k F)`) produces `[x₂]_8` for a unique
8-dimensional point `x₂ ∈ Inc`, whose reduced closure `W₂ = cycleComponent Inc x₂`
is cut out on every chart `chartInc r s a b` (`a ≠ b`) by `Ideal.span {f₃, f₂}` (after
localizing at `g i`, the dehomogenization in the second variables of
`pderiv (r.succAbove i) F`, the partial derivative of the six-variable `F` with
respect to its original coordinate `r.succAbove i`, evaluated at the second point). -/
lemma cut2_on_Inc
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let P5_std := (standardProjectiveO1 5).1
    let O1 := (standardProjectiveO1 5).2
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
    let L₁ : InvertibleSheaf Inc := (InvertibleSheaf.pullback p₁).obj O1
    let L₂ : InvertibleSheaf Inc := (InvertibleSheaf.pullback p₂).obj O1
    let capInc (a b : ℕ) {n : ℤ} (β : ChowGroup Inc (n + 1)) : ChowGroup Inc n :=
      haveI := L₁.property
      haveI := L₂.property
      a • HodgeAtoms.Chow.ChowGroup.chernCap ℂ L₁.obj (n := n) β +
        b • HodgeAtoms.Chow.ChowGroup.chernCap ℂ L₂.obj (n := n) β
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    ∀ (hInt : IsIntegral Inc),
      letI : IsIntegral Inc := hInt
      ∀ (hGen10 : genericPoint Inc ∈ pointsOfDimension Inc ((9 : ℤ) + 1)),
    ∃ (x₂ : Inc) (hx₂ : x₂ ∈ pointsOfDimension Inc 8),
      capInc 1 2 (n := 8) (capInc 0 3 (n := 9)
          (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint Inc) 1,
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hGen10⟩)) =
        cycleClass ⟨Function.locallyFinsuppWithin.single x₂ 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx₂⟩ ∧
      -- On every `chartInc r s a b` (`a ≠ b`), for every `q : Spec R` with `f₃, f₂ ∈ q.asIdeal`,
      -- `chartInc r s a b q ∈ Set.range (cycleComponentι Inc x₂)`, and the localized ideal of `W₂`
      -- at `q` is generated by `{f₃, f₂}`!
      (∀ (r s a b : Fin 6) (hab : a ≠ b),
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
              Ideal.span {algebraMap R Ri f₃, algebraMap R Ri f₂})) := by
  classical
  intro P5_std O1 W55 P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5 structureInc cmp hcmp cmpW55
    j p₁ p₂ L₁ L₂ capInc coeff hInt hGen10
  letI : Inc.Over (Spec (CommRingCat.of ℂ)) := ⟨structureInc⟩
  haveI : LocallyOfFiniteType (Inc ↘ Spec (CommRingCat.of ℂ)) := inc_locallyOfFiniteType_aux
  haveI : IsLocallyNoetherian Inc :=
    LocallyOfFiniteType.isLocallyNoetherian (Inc ↘ Spec (CommRingCat.of ℂ))
  haveI : IsIntegral Inc := hInt
  obtain ⟨x₁, hx₁, hCap1, hW1Ideal⟩ := cut1_on_Inc F hF hhom hSmooth hInt hGen10
  have hc3 : coeff 3 = MvPolynomial.rename Sum.inr F := (coeff_formulas F hhom).2.2.1
  have hc2 : coeff 2 = ∑ k : Fin 6, MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F) :=
    (coeff_formulas F hhom).2.2.2
  change capInc 0 3 (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint Inc) (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hGen10⟩) =
    cycleClass ⟨Function.locallyFinsuppWithin.single x₁ (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hx₁⟩ at hCap1
  let W₁ := cycleComponent Inc x₁
  let ι₁ : W₁ ⟶ Inc := cycleComponentι Inc x₁
  letI : W₁.Over (Spec (CommRingCat.of ℂ)) := ⟨ι₁ ≫ structureInc⟩
  haveI : LocallyOfFiniteType (W₁ ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType (ι₁ ≫ structureInc); infer_instance
  haveI : IsLocallyNoetherian W₁ := HodgeAtoms.Chow.isLocallyNoetherian_cycleComponent x₁
  have hDimW₁ : Order.krullDim W₁ = ((8 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [orderKrullDim_cycleComponent]
    obtain ⟨n, hn, hn9⟩ := mem_pointsOfDimension.mp hx₁
    rw [hn]
    have hn' : n = 8 + 1 := by omega
    rw [hn']; rfl
  -- Common `ℂ`-point `z₀ ∈ W₁` from `exists_smooth_cubic_generic_point`!
  obtain ⟨x₀, y₀, hyNe, hdNe, hyF, hTan0, hxNe, hMinNe⟩ :=
    exists_smooth_cubic_generic_point F hF hhom hSmooth
  let ev0 (r s : Fin 6) : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (Sum.elim (fun i => x₀ (r.succAbove i) / x₀ r) (fun k => y₀ (s.succAbove k) / y₀ s))
  have hev0_u : ∀ r s k, ev0 r s (uCoord r k) = x₀ k / x₀ r := fun r s k => by
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove r k
    · simp [ev0, uCoord, Fin.insertNth_apply_same, div_self (hxNe k)]
    · simp [ev0, uCoord, Fin.insertNth_apply_succAbove]
  have hev0_v : ∀ r s k, ev0 r s (vCoord s k) = y₀ k / y₀ s := fun r s k => by
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove s k
    · simp [ev0, vCoord, Fin.insertNth_apply_same, div_self (hyNe k)]
    · simp [ev0, vCoord, Fin.insertNth_apply_succAbove]
  have hev0_min : ∀ r s a b, a ≠ b → ev0 r s (chartMinor r s a b) ≠ 0 := fun r s a b hab => by
    dsimp only [chartMinor]; rw [map_sub, map_mul, map_mul, hev0_u, hev0_v, hev0_u, hev0_v]
    have hfac : x₀ a / x₀ r * (y₀ b / y₀ s) - x₀ b / x₀ r * (y₀ a / y₀ s) =
        (x₀ a * y₀ b - x₀ b * y₀ a) / (x₀ r * y₀ s) := by ring
    rw [hfac]; exact div_ne_zero (hMinNe a b hab) (mul_ne_zero (hxNe r) (hyNe s))
  have hev0_f3 : ∀ r s, ev0 r s (dehomog2 r s (coeff 3)) = 0 := fun r s => by
    rw [hc3]
    have hComp : (ev0 r s).comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) =
        MvPolynomial.aeval (fun k => y₀ k / y₀ s) := by
      apply MvPolynomial.algHom_ext; intro k; simp [dehomog2, hev0_v]
    change ((ev0 r s).comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr))) F = 0
    rw [hComp]
    have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
    have hEq : (fun k => y₀ k / y₀ s) = (y₀ s)⁻¹ • y₀ := by funext k; simp [div_eq_inv_mul]
    change MvPolynomial.eval (fun k => y₀ k / y₀ s) F = 0
    rw [hEq, hhomF.eval_smul, hyF, mul_zero]
  have hhomDeriv : ∀ k : Fin 6, (MvPolynomial.pderiv k F).IsHomogeneous 2 := by
    intro k
    have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
    intro d hd; rw [MvPolynomial.coeff_pderiv] at hd
    have hd' : F.coeff (d + Finsupp.single k 1) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hd; exact hd rfl
    have h3 := hhomF hd'
    have h1 : Finsupp.weight (1 : Fin 6 → ℕ) (Finsupp.single k 1) = 1 := by
      simp [Finsupp.weight_apply]
    rw [map_add, h1] at h3
    omega
  have hev0_g : ∀ r s k, ev0 r s (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) ≠ 0 := by
    intro r s k
    have hComp : (ev0 r s).comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) =
        MvPolynomial.aeval (fun m => y₀ m / y₀ s) := by
      apply MvPolynomial.algHom_ext; intro m; simp [dehomog2, hev0_v]
    change ((ev0 r s).comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr))) (MvPolynomial.pderiv k F) ≠ 0
    rw [hComp]
    have hEq : (fun m => y₀ m / y₀ s) = (y₀ s)⁻¹ • y₀ := by funext m; simp [div_eq_inv_mul]
    change MvPolynomial.eval (fun m => y₀ m / y₀ s) (MvPolynomial.pderiv k F) ≠ 0
    rw [hEq, (hhomDeriv k).eval_smul]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hyNe s))) (hdNe k)
  have hev0_f2 : ∀ r s, ev0 r s (dehomog2 r s (coeff 2)) = 0 := fun r s => by
    rw [hc2, map_sum, map_sum]
    have hterm : ∀ k : Fin 6, ev0 r s (dehomog2 r s (MvPolynomial.X (Sum.inl k) *
        MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) =
        (x₀ r)⁻¹ * (y₀ s)⁻¹ ^ 2 * (x₀ k * MvPolynomial.eval y₀ (MvPolynomial.pderiv k F)) := by
      intro k
      rw [map_mul, map_mul]
      have hu : ev0 r s (dehomog2 r s (MvPolynomial.X (Sum.inl k))) = (x₀ r)⁻¹ * x₀ k := by
        simpa [dehomog2, div_eq_inv_mul, mul_comm] using hev0_u r s k
      have hd : ev0 r s (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) =
          (y₀ s)⁻¹ ^ 2 * MvPolynomial.eval y₀ (MvPolynomial.pderiv k F) := by
        have hComp : (ev0 r s).comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) =
            MvPolynomial.aeval (fun m => y₀ m / y₀ s) := by
          apply MvPolynomial.algHom_ext; intro m; simp [dehomog2, hev0_v]
        change ((ev0 r s).comp ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr))) (MvPolynomial.pderiv k F) = _
        rw [hComp]
        have hEq : (fun m => y₀ m / y₀ s) = (y₀ s)⁻¹ • y₀ := by funext m; simp [div_eq_inv_mul]
        change MvPolynomial.eval (fun m => y₀ m / y₀ s) (MvPolynomial.pderiv k F) = _
        rw [hEq, (hhomDeriv k).eval_smul]
      rw [hu, hd]; ring
    simp_rw [hterm, ← Finset.mul_sum, hTan0, mul_zero]
  -- For every `(r, s, a, b)` with `a ≠ b`, construct the affine chart `chartW1 : Spec Q1 ⟶ W₁`!
  let Idx1 := {p : Fin 6 × Fin 6 × Fin 6 × Fin 6 // p.2.2.1 ≠ p.2.2.2}
  let R1 (idx : Idx1) : Type := Localization.Away (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)
  let f₃R (idx : Idx1) : R1 idx :=
    algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (R1 idx) (dehomog2 idx.1.1 idx.1.2.1 (coeff 3))
  let Q1 (idx : Idx1) : Type := R1 idx ⧸ Ideal.span ({f₃R idx} : Set (R1 idx))
  -- Build `chartW1 idx : Spec (Q1 idx) ⟶ W₁` via `subscheme_chart_of_ideal_eq`!
  have hChartW1 : ∀ idx : Idx1,
      ∃ (φW1 : Spec (CommRingCat.of (Q1 idx)) ⟶ W₁) (hOpen : IsOpenImmersion φW1),
        φW1 ≫ ι₁ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f₃R idx}))) ≫
          chartInc idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 ∧
        (haveI := hOpen; φW1.opensRange = ι₁ ⁻¹ᵁ (chartInc idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2).opensRange) := by
    intro idx
    haveI : IsOpenImmersion (chartInc idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2) :=
      (chartInc_properties F).1 idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2
    have hAff := isAffineOpen_opensRange (chartInc idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)
    obtain ⟨φW1, hOpen, hC, hR⟩ := subscheme_chart_of_ideal_eq
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₁}, isClosed_closure⟩)
      (chartInc idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2) hAff
      (Ideal.span {f₃R idx}) (hW1Ideal idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2 hAff)
    exact ⟨φW1, hOpen, hC, hR⟩
  choose chartW1 hChartW1_open hChartW1_comp hChartW1_range using hChartW1
  -- Identify `Q1 idx` as a localization of `MvPolynomial (Fin 5) A_s` (so it's a Noetherian integral domain!),
  -- where `A_s := MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {dehomog s F}`!
  have hQ1Domain : ∀ idx : Idx1, IsDomain (Q1 idx) ∧ IsNoetherianRing (Q1 idx) := by
    intro idx
    have hMinNe0 : chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 ≠ 0 := fun h =>
      hev0_min idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2 (by rw [h, map_zero])
    haveI : IsNoetherianRing (R1 idx) :=
      IsLocalization.isNoetherianRing
        (Submonoid.powers (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)) (R1 idx) inferInstance
    have hNoeth : IsNoetherianRing (Q1 idx) := Ideal.Quotient.isNoetherianRing _
    -- `Ideal.span {f₃R idx}` is prime in `R1 idx` (proved exactly as in `cut1_on_Inc` since `ev0` kills `f₃` and not `minor`!).
    have hP55 : (Ideal.span ({dehomog2 idx.1.1 idx.1.2.1 (coeff 3)} :
        Set (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).IsPrime := by
      rw [hc3]; exact span_dehomog2_rename_inr_isPrime F hF hhom hSmooth idx.1.1 idx.1.2.1
    have hDisj : Disjoint (Submonoid.powers (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2) :
          Set (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))
        ((Ideal.span ({dehomog2 idx.1.1 idx.1.2.1 (coeff 3)} : Set (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)) :
          Ideal (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)) : Set (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hmem
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hP55.mem_of_pow_mem n hmem)
      have h0 := congrArg (ev0 idx.1.1 idx.1.2.1) hq
      rw [map_mul, hev0_f3, zero_mul] at h0
      exact hev0_min idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2 h0
    have hP : (Ideal.span ({f₃R idx} : Set (R1 idx))).IsPrime := by
      have hMap := IsLocalization.isPrime_of_isPrime_disjoint
        (Submonoid.powers (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)) (R1 idx) _ hP55 hDisj
      rwa [Ideal.map_span, Set.image_singleton] at hMap
    exact ⟨Ideal.Quotient.isDomain (Ideal.span {f₃R idx}), hNoeth⟩
  -- For each `idx : Idx1`, define `f₂Q idx : Q1 idx` and `gQ idx : Fin 5 → Q1 idx`.
  let f₂Q (idx : Idx1) : Q1 idx :=
    Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (R1 idx)
      (dehomog2 idx.1.1 idx.1.2.1 (coeff 2)))
  let gQ (idx : Idx1) (i : Fin 5) : Q1 idx :=
    Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (R1 idx)
      (dehomog2 idx.1.1 idx.1.2.1 (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (idx.1.1.succAbove i) F))))
  -- Show `f₂Q idx ≠ 0` and `gQ idx i ≠ 0` in `Q1 idx`!
  have hgQ_ne : ∀ (idx : Idx1) (i : Fin 5), gQ idx i ≠ 0 := by
    intro idx i h0
    -- Evaluate at `ev0` (which kills `f₃` and maps `g_i` to a nonzero scalar!):
    let evLoc : R1 idx →+* ℂ :=
      IsLocalization.Away.lift (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)
        (isUnit_iff_ne_zero.mpr (hev0_min idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2))
    let evQ : Q1 idx →+* ℂ := Ideal.Quotient.lift (Ideal.span {f₃R idx}) evLoc (by
      intro a ha; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        hev0_f3, zero_mul])
    have h1 := congrArg evQ h0
    rw [map_zero] at h1
    change evLoc (algebraMap _ _ _) = 0 at h1
    rw [IsLocalization.Away.lift_eq] at h1
    exact hev0_g idx.1.1 idx.1.2.1 (idx.1.1.succAbove i) h1
  have hf₂Q_ne : ∀ (idx : Idx1), f₂Q idx ≠ 0 := by
    intro idx h0
    -- Evaluate at `(u_0 = x₀/x₀ r + e_0, y₀/y₀ s)`? Even simpler: `f₂ = g_r + ∑ g_{r.succAbove i} * u_i`!
    -- Evaluate at `(u_i = 0 for all i, y₀ / y₀ s)`: if `u = e_r`, wait — `minor(a, b)` could vanish at `u = e_r`,
    -- so instead evaluate at `u = x₀ / x₀ r + t • e_{r.succAbove 0}` where `t` avoids the zero of `minor`!
    -- Actually `Q1 idx` is a localization of `A_s[u]` at `minor`, and `f₂` in `A_s[u]` has `u_0`-coefficient `g_{r.succAbove 0} ≠ 0`!
    -- Let `t ∈ ℂ` be nonzero with `ev_t(minor) ≠ 0` (exists since at `t = 0` it equals `hev0_min ≠ 0`!):
    let evT (t : ℂ) : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval (Sum.elim
        (fun i => x₀ (idx.1.1.succAbove i) / x₀ idx.1.1 + if i = 0 then t else 0)
        (fun k => y₀ (idx.1.2.1.succAbove k) / y₀ idx.1.2.1))
    -- As a polynomial in `t`, `evT t (chartMinor)` is nonzero at `t = 0`, so it has at most finitely many roots;
    -- while `evT t (dehomog2 (coeff 2)) = t * (∂_{r.succAbove 0} F)(y₀ / y₀ s)` is nonzero for ALL `t ≠ 0`!
    let Pmin : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C (Sum.elim
        (fun i => Polynomial.C (x₀ (idx.1.1.succAbove i) / x₀ idx.1.1) + if i = 0 then Polynomial.X else 0)
        (fun k => Polynomial.C (y₀ (idx.1.2.1.succAbove k) / y₀ idx.1.2.1)))
        (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)
    have hPmin_ev : ∀ t : ℂ, Pmin.eval t = evT t (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2) := fun t => by
      dsimp only [Pmin]
      rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
      have hId : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext; simp
      rw [hId]
      change MvPolynomial.eval₂ (RingHom.id ℂ) _ _ = _
      congr 1; funext x; cases x with
      | inl i => simp [evT]; split_ifs <;> simp
      | inr k => simp [evT]
    have hPmin_ne : Pmin ≠ 0 := fun h => by
      have h0 := congrArg (Polynomial.eval 0) h
      rw [hPmin_ev 0, Polynomial.eval_zero] at h0
      have hEv0 : evT 0 = ev0 idx.1.1 idx.1.2.1 := by
        apply MvPolynomial.algHom_ext; rintro (i | k) <;> simp [evT, ev0]
      rw [hEv0] at h0
      exact hev0_min idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2 h0
    obtain ⟨t, ht0, htmin⟩ : ∃ t : ℂ, t ≠ 0 ∧ evT t (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2) ≠ 0 := by
      obtain ⟨t, ht⟩ := (Set.infinite_univ.diff ((Finset.finite_toSet Pmin.roots.toFinset).union (Set.finite_singleton 0))).nonempty
      refine ⟨t, fun h => ht.2 (Or.inr h), fun h => ht.2 (Or.inl ?_)⟩
      rw [← hPmin_ev t] at h
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPmin_ne).mpr h)
    let evLocT : R1 idx →+* ℂ :=
      IsLocalization.Away.lift (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)
        (isUnit_iff_ne_zero.mpr htmin)
    have hevT_v : ∀ G : MvPolynomial (Fin 6) ℂ,
        evT t (dehomog2 idx.1.1 idx.1.2.1 (MvPolynomial.rename Sum.inr G)) =
          ev0 idx.1.1 idx.1.2.1 (dehomog2 idx.1.1 idx.1.2.1 (MvPolynomial.rename Sum.inr G)) := by
      intro G
      change ((evT t).comp ((dehomog2 idx.1.1 idx.1.2.1).comp (MvPolynomial.rename Sum.inr))) G =
        ((ev0 idx.1.1 idx.1.2.1).comp ((dehomog2 idx.1.1 idx.1.2.1).comp (MvPolynomial.rename Sum.inr))) G
      congr 1; apply MvPolynomial.algHom_ext; intro k
      obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove idx.1.2.1 k
      · simp [evT, ev0, dehomog2, vCoord, Fin.insertNth_apply_same]
      · simp [evT, ev0, dehomog2, vCoord, Fin.insertNth_apply_succAbove]
    let evQT : Q1 idx →+* ℂ := Ideal.Quotient.lift (Ideal.span {f₃R idx}) evLocT (by
      intro a ha; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hc3, hevT_v, ← hc3,
        show ev0 idx.1.1 idx.1.2.1 (dehomog2 idx.1.1 idx.1.2.1 (coeff 3)) = 0 from hev0_f3 _ _, zero_mul])
    have h1 := congrArg evQT h0
    rw [map_zero] at h1
    change evLocT (algebraMap _ _ _) = 0 at h1
    rw [IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    rw [hc2, map_sum, map_sum] at h1
    -- Compute `evT t (dehomog2 (coeff 2)) = ev0 (dehomog2 (coeff 2)) + t * ev0 (g_{r.succAbove 0})`!
    have hDiff : ∑ k : Fin 6, evT t (dehomog2 idx.1.1 idx.1.2.1
          (MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) =
        (∑ k : Fin 6, ev0 idx.1.1 idx.1.2.1 (dehomog2 idx.1.1 idx.1.2.1
          (MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F)))) +
        t * ev0 idx.1.1 idx.1.2.1 (dehomog2 idx.1.1 idx.1.2.1
          (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (idx.1.1.succAbove 0) F))) := by
      have hterm : ∀ k : Fin 6, evT t (dehomog2 idx.1.1 idx.1.2.1
            (MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) =
          ev0 idx.1.1 idx.1.2.1 (dehomog2 idx.1.1 idx.1.2.1
            (MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) +
          (if k = idx.1.1.succAbove 0 then t * ev0 idx.1.1 idx.1.2.1 (dehomog2 idx.1.1 idx.1.2.1
            (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) else 0) := by
        intro k
        rw [map_mul, map_mul, map_mul, hevT_v]
        obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove idx.1.1 k
        · have hne : idx.1.1 ≠ idx.1.1.succAbove 0 := (Fin.succAbove_ne _ _).symm
          simp [evT, ev0, dehomog2, uCoord, Fin.insertNth_apply_same, hne]
        · by_cases hi : i = 0
          · subst hi; simp [evT, ev0, dehomog2, uCoord, Fin.insertNth_apply_succAbove, add_mul]
          · have hne : idx.1.1.succAbove i ≠ idx.1.1.succAbove 0 := fun h => hi (Fin.succAbove_right_injective h)
            simp [evT, ev0, dehomog2, uCoord, Fin.insertNth_apply_succAbove, hi, hne]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hDiff] at h1
    have hSum0 : ∑ k : Fin 6, ev0 idx.1.1 idx.1.2.1 (dehomog2 idx.1.1 idx.1.2.1
        (MvPolynomial.X (Sum.inl k) * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv k F))) = 0 := by
      simpa [hc2, map_sum] using hev0_f2 idx.1.1 idx.1.2.1
    rw [hSum0, zero_add] at h1
    exact mul_ne_zero ht0 (hev0_g idx.1.1 idx.1.2.1 (idx.1.1.succAbove 0)) h1
  -- Apply `chernCap_bihomogeneous_poly` to `x₁` with `coeff 2` (`a = 1, b = 2`)!
  have hp₁ : p₁ ≫ P5_std.hom = structureInc := by
    dsimp only [p₁, j, structureInc]
    rw [Category.assoc, Category.assoc]; congr 1
    rw [← cancel_epi cmpW55, ← Category.assoc cmpW55, IsIso.hom_inv_id, Category.id_comp,
      ← Category.assoc cmpW55, pullback.lift_fst, Category.assoc, hcmp]
  have hp₂ : p₂ ≫ P5_std.hom = structureInc := by
    dsimp only [p₂, j, structureInc]
    rw [Category.assoc, Category.assoc]; congr 1
    rw [← cancel_epi cmpW55, ← Category.assoc cmpW55, IsIso.hom_inv_id, Category.id_comp,
      ← Category.assoc cmpW55, pullback.lift_fst, Category.assoc, hcmp]
    exact pullback.condition.symm
  have hBihom2 : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u v : Fin 6 → A) (α β : A),
      MvPolynomial.aeval (Sum.elim (fun i => α * u i) (fun k => β * v k)) (coeff 2) =
        α ^ 1 * β ^ 2 * MvPolynomial.aeval (Sum.elim u v) (coeff 2) :=
    fun A _ _ u v α β => (coeff_formulas F hhom).1 2 A u v α β
  -- Common point `z₀_W1 ∈ W₁`:
  let idx0 : Idx1 := ⟨(0, 0, 0, 1), by decide⟩
  have hEvQ0 : ∀ idx : Idx1,
      let evLoc : R1 idx →+* ℂ :=
        IsLocalization.Away.lift (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)
          (isUnit_iff_ne_zero.mpr (hev0_min idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2))
      ∀ a ∈ Ideal.span ({f₃R idx} : Set (R1 idx)), evLoc a = 0 := by
    intro idx evLoc a ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hev0_f3, zero_mul]
  let evQ (idx : Idx1) : Q1 idx →+* ℂ :=
    Ideal.Quotient.lift (Ideal.span {f₃R idx})
      (IsLocalization.Away.lift (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)
        (isUnit_iff_ne_zero.mpr (hev0_min idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2)))
      (hEvQ0 idx)
  let qW1 (idx : Idx1) : Spec (CommRingCat.of (Q1 idx)) :=
    Spec.map (CommRingCat.ofHom (evQ idx)) ⟨⊥, Ideal.isPrime_bot⟩
  let z₀W₁ : W₁ := chartW1 idx0 (qW1 idx0)
  have hNonzero2 : ∃ (r₀ s₀ : Fin 6), Nonempty (((ι₁ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀ ⊓
      (ι₁ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀ : W₁.Opens)) ∧
      (letI : Algebra ℂ Γ(W₁, (ι₁ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀ ⊓ (ι₁ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s₀) :=
        ((W₁.presheaf.map (homOfLE le_top).op).hom.comp
          (((ι₁ ≫ (Inc ↘ Spec (CommRingCat.of ℂ))).app ⊤).hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra
       MvPolynomial.aeval (Sum.elim
          (fun i => W₁.presheaf.map (homOfLE inf_le_left).op
            ((ι₁ ≫ p₁).app (ProjectiveSpace.U 5 ℂ r₀) (ProjectiveSpace.xDiv r₀ i)))
          (fun k => W₁.presheaf.map (homOfLE inf_le_right).op
            ((ι₁ ≫ p₂).app (ProjectiveSpace.U 5 ℂ s₀) (ProjectiveSpace.xDiv s₀ k)))) (coeff 2) ≠ 0) := by
    refine ⟨0, 0, ⟨⟨z₀W₁, ?_⟩⟩, ?_⟩
    · have hMem : ι₁ z₀W₁ ∈ (chartInc 0 0 0 1).opensRange := by
        dsimp only [z₀W₁]
        rw [← Scheme.Hom.comp_apply, hChartW1_comp idx0, Scheme.Hom.comp_apply]
        exact Set.mem_range_self _
      have hmem := (chartInc_properties F).2.2.1 0 0 0 1 hMem
      exact ⟨by show (ι₁ ≫ p₁) _ ∈ ProjectiveSpace.U 5 ℂ 0; rw [Scheme.Hom.comp_apply]; exact hmem.1,
        by show (ι₁ ≫ p₂) _ ∈ ProjectiveSpace.U 5 ℂ 0; rw [Scheme.Hom.comp_apply]; exact hmem.2⟩
    · intro h0
      have hLe0 : ⊤ ≤ (chartW1 idx0) ⁻¹ᵁ ((ι₁ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ 0 ⊓
          (ι₁ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ 0) := by
        intro q _
        have hMem : ι₁ (chartW1 idx0 q) ∈ (chartInc 0 0 0 1).opensRange := by
          rw [← Scheme.Hom.comp_apply, hChartW1_comp idx0, Scheme.Hom.comp_apply]
          exact Set.mem_range_self _
        have hmem := (chartInc_properties F).2.2.1 0 0 0 1 hMem
        exact ⟨by show (ι₁ ≫ p₁) _ ∈ ProjectiveSpace.U 5 ℂ 0; rw [Scheme.Hom.comp_apply]; exact hmem.1,
          by show (ι₁ ≫ p₂) _ ∈ ProjectiveSpace.U 5 ℂ 0; rw [Scheme.Hom.comp_apply]; exact hmem.2⟩
      have hEv := evalQ_pullback_chart F ι₁ 0 0 0 1
        (Ideal.Quotient.mk (Ideal.span {f₃R idx0})) (chartW1 idx0) (hChartW1_comp idx0) (coeff 2) hLe0
      have h1 := congrArg (fun x => (Scheme.ΓSpecIso (.of (Q1 idx0))).hom ((chartW1 idx0).appLE _ ⊤ hLe0 x)) h0
      rw [map_zero, map_zero] at h1
      exact hf₂Q_ne idx0 (hEv.symm.trans h1)
  obtain ⟨γ2, hγ2_ord, hγ2_chow⟩ :=
    chernCap_bihomogeneous_poly p₁ p₂ hp₁ hp₂
      (show x₁ ∈ pointsOfDimension Inc ((8 : ℤ) + 1) from hx₁) 1 2 (coeff 2) hBihom2 hNonzero2
  -- Cover `W₁` by Type 1 charts `Spec (Localization.Away (gQ idx i))` (`i : Fin 5`)
  -- and Type 2 charts `Spec (Localization.Away (f₂Q idx))`!
  let Idx2 := Idx1 × Option (Fin 5)
  let locElem (k : Idx2) : Q1 k.1 :=
    match k.2 with
    | some i => gQ k.1 i
    | none => f₂Q k.1
  have hLocNe : ∀ k : Idx2, locElem k ≠ 0 := fun ⟨idx, opt⟩ => by
    cases opt with
    | some i => exact hgQ_ne idx i
    | none => exact hf₂Q_ne idx
  let R2 (k : Idx2) : Type := Localization.Away (locElem k)
  haveI : ∀ k : Idx2, IsDomain (R2 k) := fun k => by
    haveI := (hQ1Domain k.1).1
    exact IsLocalization.isDomain_of_le_nonZeroDivisors (R2 k) (M := Submonoid.powers (locElem k)) (by
      rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (hLocNe k)))
  haveI : ∀ k : Idx2, IsNoetherianRing (R2 k) := fun k => by
    haveI := (hQ1Domain k.1).2
    exact IsLocalization.isNoetherianRing (Submonoid.powers (locElem k)) (R2 k) inferInstance
  let φ2 (k : Idx2) : Spec (CommRingCat.of (R2 k)) ⟶ W₁ :=
    Spec.map (CommRingCat.ofHom (algebraMap (Q1 k.1) (R2 k))) ≫ chartW1 k.1
  haveI : ∀ k : Idx2, IsOpenImmersion (φ2 k) := fun k => by
    haveI := hChartW1_open k.1
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (Q1 k.1) (R2 k)))) :=
      IsOpenImmersion.of_isLocalization (locElem k)
    infer_instance
  -- Verify `φ2` covers ALL of `W₁` (using `cubic_chart_dehomog_prime_and_jacobian`'s `Ideal.span = ⊤`!).
  have hCov2 : ∀ w : W₁, ∃ k : Idx2, w ∈ (φ2 k).opensRange := by
    intro w
    obtain ⟨r, s, a, b, hmem⟩ := (chartInc_properties F).2.2.2.1 (ι₁ w)
    have hab : a ≠ b := by
      rintro rfl; obtain ⟨q, -⟩ := hmem
      have h0 : chartMinor r s a a = 0 := by simp [chartMinor]
      have hUnit : IsUnit (0 : Localization.Away (chartMinor r s a a)) := by
        have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (chartMinor r s a a)) (chartMinor r s a a)
        have h2 : algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a a)) (chartMinor r s a a) = 0 := by
          rw [h0, map_zero]
        exact h2 ▸ h1
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (zero_mem _) hUnit)
    let idx : Idx1 := ⟨(r, s, a, b), hab⟩
    have hwChart : w ∈ (chartW1 idx).opensRange := by
      rw [hChartW1_range idx]; exact hmem
    obtain ⟨q, rfl⟩ := hwChart
    by_cases hf2 : f₂Q idx ∈ q.asIdeal
    · -- Since `f₂ = g_r + ∑_{i : Fin 5} g_{r.succAbove i} * u_i ∈ q.asIdeal`, some `gQ idx i ∉ q.asIdeal`!
      have hex : ∃ i : Fin 5, gQ idx i ∉ q.asIdeal := by
        have hf3Q : Ideal.Quotient.mk (Ideal.span {f₃R idx})
            (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (R1 idx)
              (dehomog2 r s (MvPolynomial.rename Sum.inr F))) ∈ q.asIdeal := by
          have h0 : Ideal.Quotient.mk (Ideal.span {f₃R idx}) (f₃R idx) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [← hc3]
          change Ideal.Quotient.mk (Ideal.span {f₃R idx}) (f₃R idx) ∈ q.asIdeal
          rw [h0]; exact zero_mem _
        exact exists_pderiv_notMem_of_f3_f2 F hF hhom hSmooth r s a b
          (Ideal.Quotient.mk (Ideal.span {f₃R idx})) q.asIdeal q.isPrime hf3Q (hc2 ▸ hf2)
      obtain ⟨i, hi⟩ := hex
      have hqMem : q ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap (Q1 idx) (R2 (idx, some i))))) :=
        mem_range_specMap_away (gQ idx i) q hi
      obtain ⟨q', hq'⟩ := hqMem
      exact ⟨(idx, some i), q', by dsimp only [φ2]; rw [Scheme.Hom.comp_apply, hq']⟩
    · have hqMem : q ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap (Q1 idx) (R2 (idx, none))))) :=
        mem_range_specMap_away (f₂Q idx) q hf2
      obtain ⟨q', hq'⟩ := hqMem
      exact ⟨(idx, none), q', by dsimp only [φ2]; rw [Scheme.Hom.comp_apply, hq']⟩
  let f2 (k : Idx2) : R2 k := algebraMap (Q1 k.1) (R2 k) (f₂Q k.1)
  have hf2_ne : ∀ k : Idx2, f2 k ≠ 0 := fun k h0 => by
    haveI := (hQ1Domain k.1).1
    exact hf₂Q_ne k.1 ((IsLocalization.map_eq_zero_iff (Submonoid.powers (locElem k)) _ _).mp h0 |>.elim
      fun ⟨c, hc⟩ hcm => by
        obtain ⟨n, rfl⟩ := hc
        exact (mul_eq_zero.mp hcm).resolve_left (pow_ne_zero n (hLocNe k)))
  -- On Type 2 (`none`), `f2` is a unit; on Type 1 (`some i`), `Ideal.span {f2}` is prime (via `isPrime_span_linear_mvPoly`)!
  have hPrime2 : ∀ k : Idx2, IsUnit (f2 k) ∨ (Ideal.span ({f2 k} : Set (R2 k))).IsPrime := by
    rintro ⟨idx, opt⟩
    cases opt with
    | none =>
      left
      exact IsLocalization.Away.algebraMap_isUnit (f₂Q idx)
    | some i =>
      exact cut2_chart_prime F hF hhom hSmooth idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2 i
        (hQ1Domain idx).1 (hgQ_ne idx i)
  -- Common point `z₀W₁` lies in every Type 1 chart `φ2 (idx, some i)` with `f2 ∈ q.asIdeal`!
  have hz₀_W1 : ∀ k : Idx2, ¬ IsUnit (f2 k) →
      ∃ q : Spec (CommRingCat.of (R2 k)), φ2 k q = z₀W₁ ∧ f2 k ∈ q.asIdeal := by
    rintro ⟨idx, opt⟩ hnu
    cases opt with
    | none => exact absurd (IsLocalization.Away.algebraMap_isUnit (f₂Q idx)) hnu
    | some i =>
      have hg0 : evQ idx (gQ idx i) ≠ 0 := by
        change IsLocalization.Away.lift (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)
          (isUnit_iff_ne_zero.mpr (hev0_min idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2))
          (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (R1 idx) _) ≠ 0
        rw [IsLocalization.Away.lift_eq]; exact hev0_g idx.1.1 idx.1.2.1 (idx.1.1.succAbove i)
      let evR2 : R2 (idx, some i) →+* ℂ :=
        IsLocalization.Away.lift (gQ idx i) (isUnit_iff_ne_zero.mpr hg0)
      let q2 : Spec (CommRingCat.of (R2 (idx, some i))) :=
        Spec.map (CommRingCat.ofHom evR2) ⟨⊥, Ideal.isPrime_bot⟩
      refine ⟨q2, ?_, ?_⟩
      · -- `φ2 (idx, some i) q2 = chartW1 idx (qW1 idx) = z₀W₁` (check after applying closed immersion `ι₁`!)
        apply ι₁.isClosedEmbedding.injective
        have h1 : ι₁ (φ2 (idx, some i) q2) =
            (Spec.map (CommRingCat.ofHom (evR2.comp ((algebraMap (Q1 idx) (R2 (idx, some i))).comp
              (Ideal.Quotient.mk (Ideal.span {f₃R idx}))))) ≫
              chartInc idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2) ⟨⊥, Ideal.isPrime_bot⟩ := by
          have hC : Spec.map (CommRingCat.ofHom evR2) ≫ φ2 (idx, some i) ≫ ι₁ =
              Spec.map (CommRingCat.ofHom (evR2.comp ((algebraMap (Q1 idx) (R2 (idx, some i))).comp
                (Ideal.Quotient.mk (Ideal.span {f₃R idx}))))) ≫
                chartInc idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 := by
            dsimp only [φ2]
            rw [Category.assoc, hChartW1_comp idx, ← Category.assoc, ← Category.assoc,
              ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
          trans ((Spec.map (CommRingCat.ofHom evR2) ≫ φ2 (idx, some i) ≫ ι₁) ⟨⊥, Ideal.isPrime_bot⟩)
          · have hA := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom evR2)) (φ2 (idx, some i) ≫ ι₁) ⟨⊥, Ideal.isPrime_bot⟩
            rw [Scheme.Hom.comp_apply (φ2 (idx, some i)) ι₁] at hA
            exact hA.symm
          · exact congrArg (fun (f : Spec (.of ℂ) ⟶ Inc) => f ⟨⊥, Ideal.isPrime_bot⟩) hC
        have h2 : ι₁ z₀W₁ =
            (Spec.map (CommRingCat.ofHom ((evQ idx0).comp (Ideal.Quotient.mk (Ideal.span {f₃R idx0})))) ≫
              chartInc 0 0 0 1) ⟨⊥, Ideal.isPrime_bot⟩ := by
          have hC0 : Spec.map (CommRingCat.ofHom (evQ idx0)) ≫ chartW1 idx0 ≫ ι₁ =
              Spec.map (CommRingCat.ofHom ((evQ idx0).comp (Ideal.Quotient.mk (Ideal.span {f₃R idx0})))) ≫
                chartInc 0 0 0 1 := by
            rw [hChartW1_comp idx0, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          trans ((Spec.map (CommRingCat.ofHom (evQ idx0)) ≫ chartW1 idx0 ≫ ι₁) ⟨⊥, Ideal.isPrime_bot⟩)
          · have hA0 := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (evQ idx0))) (chartW1 idx0 ≫ ι₁) ⟨⊥, Ideal.isPrime_bot⟩
            rw [Scheme.Hom.comp_apply (chartW1 idx0) ι₁] at hA0
            exact hA0.symm
          · exact congrArg (fun (f : Spec (.of ℂ) ⟶ Inc) => f ⟨⊥, Ideal.isPrime_bot⟩) hC0
        have hEqHom : evR2.comp ((algebraMap (Q1 idx) (R2 (idx, some i))).comp
            (Ideal.Quotient.mk (Ideal.span {f₃R idx}))) =
            IsLocalization.Away.lift (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)
              (isUnit_iff_ne_zero.mpr (hev0_min idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2)) := by
          ext x
          change evR2 (algebraMap (Q1 idx) (R2 (idx, some i)) (Ideal.Quotient.mk _ x)) = _
          rw [IsLocalization.Away.lift_eq]; rfl
        have hEqHom0 : (evQ idx0).comp (Ideal.Quotient.mk (Ideal.span {f₃R idx0})) =
            IsLocalization.Away.lift (chartMinor 0 0 0 1) (isUnit_iff_ne_zero.mpr (hev0_min 0 0 0 1 (by decide))) := rfl
        rw [h1, h2, hEqHom, hEqHom0]
        apply openImmP5.isOpenEmbedding.injective
        have hPtIdx := chartInc_eval_pt0 x₀ y₀ hxNe hyNe hMinNe idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2
          (hev0_min idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2)
        have hPt0 := chartInc_eval_pt0 x₀ y₀ hxNe hyNe hMinNe 0 0 0 1 (by decide)
          (hev0_min 0 0 0 1 (by decide))
        have hEq := congrArg (fun (f : Spec (.of ℂ) ⟶ Prod) => f ⟨⊥, Ideal.isPrime_bot⟩) (hPtIdx.trans hPt0.symm)
        rw [← Category.assoc, ← Category.assoc] at hEq
        exact (Scheme.Hom.comp_apply _ openImmP5 _).symm.trans (hEq.trans (Scheme.Hom.comp_apply _ openImmP5 _))
      · change evR2 (f2 (idx, some i)) ∈ (⊥ : Ideal ℂ)
        rw [Ideal.mem_bot]
        dsimp only [f2, evR2]
        rw [IsLocalization.Away.lift_eq]
        change IsLocalization.Away.lift (chartMinor idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2)
          (isUnit_iff_ne_zero.mpr (hev0_min idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 idx.2))
          (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (R1 idx) _) = 0
        rw [IsLocalization.Away.lift_eq]
        exact hev0_f2 idx.1.1 idx.1.2.1
  have hNonUnit2 : ¬ IsUnit (f2 (idx0, some 0)) := by
    intro hu
    have hg0 : evQ idx0 (gQ idx0 0) ≠ 0 := by
      change IsLocalization.Away.lift (chartMinor 0 0 0 1)
        (isUnit_iff_ne_zero.mpr (hev0_min 0 0 0 1 (by decide)))
        (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (R1 idx0) _) ≠ 0
      rw [IsLocalization.Away.lift_eq]; exact hev0_g 0 0 (Fin.succAbove 0 0)
    let evR2 : R2 (idx0, some 0) →+* ℂ :=
      IsLocalization.Away.lift (gQ idx0 0) (isUnit_iff_ne_zero.mpr hg0)
    have h0 : evR2 (f2 (idx0, some 0)) = 0 := by
      dsimp only [f2, evR2]; rw [IsLocalization.Away.lift_eq]
      change IsLocalization.Away.lift (chartMinor 0 0 0 1)
        (isUnit_iff_ne_zero.mpr (hev0_min 0 0 0 1 (by decide)))
        (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (R1 idx0) _) = 0
      rw [IsLocalization.Away.lift_eq]; exact hev0_f2 0 0
    exact not_isUnit_zero (h0 ▸ hu.map evR2)
  have hOrd2 : ∀ (k : Idx2) (q : Spec (CommRingCat.of (R2 k))),
      (γ2 : AlgebraicCycle W₁ ℤ) (φ2 k q) =
        (Spec (CommRingCat.of (R2 k))).ord
          ((Spec (CommRingCat.of (R2 k))).germToFunctionField ⊤
            ((Scheme.ΓSpecIso (.of (R2 k))).inv (f2 k))) q := by
    intro k q
    have hLe2 : ⊤ ≤ (φ2 k) ⁻¹ᵁ ((ι₁ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ k.1.1.1 ⊓
        (ι₁ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ k.1.1.2.1) := by
      intro q' _
      have h : ι₁ (φ2 k q') ∈ (chartInc k.1.1.1 k.1.1.2.1 k.1.1.2.2.1 k.1.1.2.2.2).opensRange := by
        dsimp only [φ2]
        rw [← Scheme.Hom.comp_apply, Category.assoc, hChartW1_comp k.1, ← Category.assoc,
          Scheme.Hom.comp_apply]
        exact Set.mem_range_self _
      have hmem := (chartInc_properties F).2.2.1 _ _ _ _ h
      exact ⟨by show (ι₁ ≫ p₁) _ ∈ ProjectiveSpace.U 5 ℂ _; rw [Scheme.Hom.comp_apply]; exact hmem.1,
        by show (ι₁ ≫ p₂) _ ∈ ProjectiveSpace.U 5 ℂ _; rw [Scheme.Hom.comp_apply]; exact hmem.2⟩
    have hMem : φ2 k q ∈ (ι₁ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ k.1.1.1 ⊓
        (ι₁ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ k.1.1.2.1 := hLe2 (show q ∈ ⊤ from trivial)
    haveI : Nonempty (((ι₁ ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ k.1.1.1 ⊓
        (ι₁ ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ k.1.1.2.1 : W₁.Opens)) := ⟨⟨φ2 k q, hMem⟩⟩
    rw [hγ2_ord k.1.1.1 k.1.1.2.1 (φ2 k q) hMem]
    exact ord_germToFunctionField_eq_spec_ord (φ2 k) hLe2
      _ (f2 k) (evalQ_pullback_chart F ι₁ k.1.1.1 k.1.1.2.1 k.1.1.2.2.1 k.1.1.2.2.2
        ((algebraMap (Q1 k.1) (R2 k)).comp (Ideal.Quotient.mk (Ideal.span {f₃R k.1})))
        (φ2 k)
        (by dsimp only [φ2]; rw [Category.assoc, hChartW1_comp k.1, ← Category.assoc,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp])
        (coeff 2) hLe2) q
  obtain ⟨x₂W, hx₂W, hGamma2, hCharts2, hDisj2⟩ :=
    chart_divisor_single_prime hDimW₁ γ2 R2 φ2 hCov2 f2 hf2_ne hOrd2 hPrime2
      (idx0, some 0) hNonUnit2 z₀W₁ hz₀_W1
  let x₂ : Inc := ι₁ x₂W
  have hx₂ : x₂ ∈ pointsOfDimension Inc 8 := by
    rw [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height ι₁]
    exact mem_pointsOfDimension.mp hx₂W
  change capInc 1 2 (cycleClass ⟨Function.locallyFinsuppWithin.single x₁ 1,
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hx₁⟩) =
    cycleClass (cyclesPushforward ι₁ γ2) at hγ2_chow
  refine ⟨x₂, hx₂, ?_, fun r s a b hab => ?_⟩
  · rw [hCap1, hγ2_chow, hGamma2]
    congr 1
    apply Subtype.ext
    ext y
    rw [Function.locallyFinsuppWithin.single_apply]
    by_cases hy : y ∈ Set.range ι₁
    · obtain ⟨w, rfl⟩ := hy
      rw [cyclesPushforward_apply, Function.locallyFinsuppWithin.single_apply]
      by_cases hw : w = x₂W
      · subst hw; simp [x₂]
      · have hne : ι₁ w ≠ x₂ := fun h => hw (ι₁.isClosedEmbedding.injective h)
        simp [hw, hne]
    · rw [cyclesPushforward_apply_of_notMem_range _ hy, if_neg (fun h => hy ⟨x₂W, h.symm⟩)]
  · -- Chart characterization of `closure {x₂}` and its vanishing ideal on `Localization.Away (g i)`!
    let idx : Idx1 := ⟨(r, s, a, b), hab⟩
    let R := Localization.Away (chartMinor r s a b)
    let f₃ : R := f₃R idx
    let f₂ : R := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s (coeff 2))
    let g : Fin 5 → R := fun i =>
      algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F)))
    have hClos : ∀ q : Spec (CommRingCat.of R),
        chartInc r s a b q ∈ closure ({x₂} : Set Inc) ↔ f₃ ∈ q.asIdeal ∧ f₂ ∈ q.asIdeal := by
      intro q
      constructor
      · intro hq
        -- `x₂ ∈ closure {x₁}`, so `closure {x₂} ⊆ closure {x₁}`, hence `f₃ ∈ q.asIdeal`!
        have hqW1 : chartInc r s a b q ∈ closure ({x₁} : Set Inc) := by
          have hx₂_in : x₂ ∈ closure ({x₁} : Set Inc) :=
            (mem_cycleComponent_support_iff Inc x₁ x₂).mp x₂W.2
          exact (isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hx₂_in)) hq
        have hf3 : f₃ ∈ q.asIdeal := by
          haveI := (chartInc_properties F).1 r s a b
          have hAff := isAffineOpen_opensRange (chartInc r s a b)
          have hVan := hW1Ideal r s a b hab hAff
          have hsp : x₁ ⤳ chartInc r s a b q := specializes_iff_mem_closure.mpr hqW1
          obtain ⟨p1, hp1⟩ := hsp.mem_open (chartInc r s a b).opensRange.isOpen (Set.mem_range_self q)
          have hEqP1 : p1.asIdeal = Ideal.span {f₃} := by
            have h1 := vanishingIdeal_closure_singleton_of_prime_chart (chartInc r s a b) hAff p1 hp1
            exact h1.symm.trans hVan
          have hle : p1.asIdeal ≤ q.asIdeal :=
            (PrimeSpectrum.le_iff_specializes _ _).mpr
              ((chartInc r s a b).isOpenEmbedding.isInducing.specializes_iff.mp (hp1 ▸ hsp))
          exact hle (hEqP1.symm ▸ Ideal.subset_span rfl)
        refine ⟨hf3, ?_⟩
        -- Lift `q` to `q1 : Spec (Q1 idx)` via `Ideal.Quotient.mk`; then `chartW1 idx q1 ∈ closure {x₂W}`,
        -- so `q1` cannot lie in the unit chart `D(f₂Q idx)`, hence `f₂ ∈ q.asIdeal`!
        let q1 : Spec (CommRingCat.of (Q1 idx)) :=
          ⟨q.asIdeal.map (Ideal.Quotient.mk (Ideal.span {f₃})),
            Ideal.map_isPrime_of_surjective (H := q.isPrime) Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf3)))⟩
        have hq1_eq : ι₁ (chartW1 idx q1) = chartInc r s a b q := by
          rw [← Scheme.Hom.comp_apply, hChartW1_comp idx, Scheme.Hom.comp_apply]
          congr 1
          apply PrimeSpectrum.ext
          change (q.asIdeal.map (Ideal.Quotient.mk (Ideal.span {f₃}))).comap (Ideal.Quotient.mk _) = q.asIdeal
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
          exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf3))
        have hq1_clos : chartW1 idx q1 ∈ closure ({x₂W} : Set W₁) := by
          rw [← specializes_iff_mem_closure, ← ι₁.isClosedEmbedding.isInducing.specializes_iff,
            hq1_eq, specializes_iff_mem_closure]
          exact hq
        by_contra hf2_not
        have hf2Q_not : f₂Q idx ∉ q1.asIdeal := by
          intro hmem
          have h1 : f₂ ∈ q1.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {f₃})) := hmem
          have hEq : q1.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {f₃})) = q.asIdeal := by
            dsimp only [q1]
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
            exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf3))
          exact hf2_not (hEq ▸ h1)
        obtain ⟨q', hq'⟩ := mem_range_specMap_away (f₂Q idx) q1 hf2Q_not
        have hDisj := hDisj2 (idx, none) (IsLocalization.Away.algebraMap_isUnit (f₂Q idx)) q'
        dsimp only [φ2] at hDisj
        rw [Scheme.Hom.comp_apply, hq'] at hDisj
        exact hDisj hq1_clos
      · rintro ⟨hf3, hf2⟩
        -- Lift `q` to `q1 : Spec (Q1 idx)`. As in `hCov2`, some `gQ idx i ∉ q1.asIdeal`,
        -- so `q1` lifts to `q2 : Spec (R2 (idx, some i))` with `f2 (idx, some i) ∈ q2.asIdeal`!
        let q1 : Spec (CommRingCat.of (Q1 idx)) :=
          ⟨q.asIdeal.map (Ideal.Quotient.mk (Ideal.span {f₃})),
            Ideal.map_isPrime_of_surjective (H := q.isPrime) Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf3)))⟩
        have hq1_eq : ι₁ (chartW1 idx q1) = chartInc r s a b q := by
          rw [← Scheme.Hom.comp_apply, hChartW1_comp idx, Scheme.Hom.comp_apply]
          congr 1; apply PrimeSpectrum.ext
          change (q.asIdeal.map (Ideal.Quotient.mk (Ideal.span {f₃}))).comap (Ideal.Quotient.mk _) = q.asIdeal
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
          exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf3))
        have hf2Q_in : f₂Q idx ∈ q1.asIdeal := Ideal.mem_map_of_mem _ hf2
        obtain ⟨k, q2, hq2⟩ := hCov2 (chartW1 idx q1)
        -- If `k = (idx', none)` then `f2` is a unit, wait: we want `k = (idx, some i)` specifically!
        -- Repeat the 5-line Jacobian check: some `gQ idx i ∉ q1.asIdeal`!
        have hex : ∃ i : Fin 5, gQ idx i ∉ q1.asIdeal := by
          have hf3Q : Ideal.Quotient.mk (Ideal.span {f₃R idx})
              (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (R1 idx)
                (dehomog2 r s (MvPolynomial.rename Sum.inr F))) ∈ q1.asIdeal := by
            have h0 : Ideal.Quotient.mk (Ideal.span {f₃R idx}) (f₃R idx) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            rw [← hc3]
            change Ideal.Quotient.mk (Ideal.span {f₃R idx}) (f₃R idx) ∈ q1.asIdeal
            rw [h0]; exact zero_mem _
          exact exists_pderiv_notMem_of_f3_f2 F hF hhom hSmooth r s a b
            (Ideal.Quotient.mk (Ideal.span {f₃R idx})) q1.asIdeal q1.isPrime hf3Q (hc2 ▸ hf2Q_in)
        obtain ⟨i, hi⟩ := hex
        obtain ⟨q', hq'⟩ := mem_range_specMap_away (gQ idx i) q1 hi
        have hf2_q' : f2 (idx, some i) ∈ q'.asIdeal := by
          have : q1.asIdeal = q'.asIdeal.comap (algebraMap (Q1 idx) (R2 (idx, some i))) :=
            congrArg PrimeSpectrum.asIdeal hq'.symm
          rw [this] at hf2Q_in
          exact hf2Q_in
        have hnu_i : ¬ IsUnit (f2 (idx, some i)) := fun hu =>
          q'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hf2_q' hu)
        have hPt2 := (hCharts2 (idx, some i) hnu_i).1
        have hsp : (⟨Ideal.span {f2 (idx, some i)}, (hPrime2 (idx, some i)).resolve_left hnu_i⟩ :
            Spec (CommRingCat.of (R2 (idx, some i)))) ⤳ q' :=
          (PrimeSpectrum.le_iff_specializes _ _).mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf2_q'))
        have hspW1 : x₂W ⤳ chartW1 idx q1 := by
          have := hsp.map (φ2 (idx, some i)).continuous
          rw [hPt2] at this
          dsimp only [φ2] at this
          rwa [Scheme.Hom.comp_apply, hq'] at this
        have hspInc : x₂ ⤳ chartInc r s a b q := hq1_eq ▸ hspW1.map ι₁.continuous
        exact specializes_iff_mem_closure.mp hspInc
    refine ⟨hClos, fun i hAff => ?_⟩
    let Ri := Localization.Away (g i)
    let φi : Spec (CommRingCat.of Ri) ⟶ Inc :=
      Spec.map (CommRingCat.ofHom (algebraMap R Ri)) ≫ chartInc r s a b
    let eΓ : Γ(Inc, φi.opensRange) →+* Ri :=
      (φi.appLE φi.opensRange ⊤ (fun q _ => ⟨q, rfl⟩) ≫ (Scheme.ΓSpecIso (.of Ri)).hom).hom
    -- Vanishing ideal of `closure {x₂}` on `φi = Spec.map (algebraMap R Ri) ≫ chartInc r s a b` is `Ideal.span {f₃, f₂}`!
    -- Since `Ri ⧸ Ideal.span {f₃, f₂} ≃ R2 (idx, some i) ⧸ Ideal.span {f2 (idx, some i)}` is an integral domain,
    -- `Ideal.span {f₃, f₂}` is PRIME in `Ri`, and `V(f₃, f₂) = φi⁻¹(closure {x₂})` by `hClos`!
    have hnu_i : ¬ IsUnit (f2 (idx, some i)) := by
      intro hu
      have hg0 : evQ idx (gQ idx i) ≠ 0 := by
        change IsLocalization.Away.lift (chartMinor r s a b)
          (isUnit_iff_ne_zero.mpr (hev0_min r s a b hab))
          (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R _) ≠ 0
        rw [IsLocalization.Away.lift_eq]; exact hev0_g r s (r.succAbove i)
      let evR2 : R2 (idx, some i) →+* ℂ :=
        IsLocalization.Away.lift (gQ idx i) (isUnit_iff_ne_zero.mpr hg0)
      have h0 : evR2 (f2 (idx, some i)) = 0 := by
        dsimp only [f2, evR2]; rw [IsLocalization.Away.lift_eq]
        change IsLocalization.Away.lift (chartMinor r s a b)
          (isUnit_iff_ne_zero.mpr (hev0_min r s a b hab))
          (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R _) = 0
        rw [IsLocalization.Away.lift_eq]; exact hev0_f2 r s
      exact not_isUnit_zero (h0 ▸ hu.map evR2)
    have hPrimeF2 : (Ideal.span ({f2 (idx, some i)} : Set (R2 (idx, some i)))).IsPrime :=
      (hPrime2 (idx, some i)).resolve_left hnu_i
    -- Map `Ri →+* R2 (idx, some i)` via `Ideal.Quotient.mk (Ideal.span {f₃})`!
    let toR2 : Ri →+* R2 (idx, some i) :=
      IsLocalization.Away.lift (g i) (by
        change IsUnit ((algebraMap (Q1 idx) (R2 (idx, some i))).comp (Ideal.Quotient.mk (Ideal.span {f₃})) (g i))
        exact IsLocalization.Away.algebraMap_isUnit (gQ idx i))
    have hComap : (Ideal.span ({f2 (idx, some i)} : Set (R2 (idx, some i)))).comap toR2 =
        Ideal.span {algebraMap R Ri f₃, algebraMap R Ri f₂} :=
      cut2_comap_span_eq f₃ f₂ (g i) (hQ1Domain idx).1 (hgQ_ne idx i)
    have hPrimeRi : (Ideal.span ({algebraMap R Ri f₃, algebraMap R Ri f₂} : Set Ri)).IsPrime := by
      rw [← hComap]; exact Ideal.IsPrime.comap toR2
    -- Now check membership in the vanishing ideal of `closure {x₂}` on `φi.opensRange` using `hClos` + `hPrimeRi`!
    let p2Ri : Spec (CommRingCat.of Ri) := ⟨Ideal.span {algebraMap R Ri f₃, algebraMap R Ri f₂}, hPrimeRi⟩
    have hp2_eq : φi p2Ri = x₂ := by
      -- `φi p2Ri ∈ closure {x₂}` (by `hClos`), and `coheight (φi p2Ri) = 2` (or directly `Spec.map toR2` maps `p2` to `p2Ri`!)
      let p2 : Spec (CommRingCat.of (R2 (idx, some i))) :=
        ⟨Ideal.span {f2 (idx, some i)}, hPrimeF2⟩
      have hSpecToR2 : Spec.map (CommRingCat.ofHom toR2) p2 = p2Ri := by
        apply PrimeSpectrum.ext; exact hComap
      have hCompToR2 : Spec.map (CommRingCat.ofHom toR2) ≫ φi = φ2 (idx, some i) ≫ ι₁ := by
        dsimp only [φi, φ2]
        rw [Category.assoc, hChartW1_comp idx, ← Category.assoc, ← Category.assoc]
        congr 1
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 2; ext x
        change toR2 (algebraMap R Ri x) = _
        exact IsLocalization.Away.lift_eq (g i) _ x
      rw [← hSpecToR2, ← Scheme.Hom.comp_apply, hCompToR2, Scheme.Hom.comp_apply,
        (hCharts2 (idx, some i) hnu_i).1]
    haveI : IsOpenImmersion (chartInc r s a b) := (chartInc_properties F).1 r s a b
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R Ri))) :=
      IsOpenImmersion.of_isLocalization (g i)
    haveI : IsOpenImmersion φi := inferInstance
    exact vanishingIdeal_closure_singleton_of_prime_chart φi hAff p2Ri hp2_eq

end HodgeAtoms.IncidenceChowClass

end
