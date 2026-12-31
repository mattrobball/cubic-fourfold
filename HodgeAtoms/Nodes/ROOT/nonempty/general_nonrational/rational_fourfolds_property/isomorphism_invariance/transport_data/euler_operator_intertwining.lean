module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.hodge_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.poincare_pairing_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.tangent_chern_class_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.correlator_series_invariance
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.fixed_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group (curveEquivalence)

/-- Under a compatible isomorphism `e : Y ≅ Y'` of smooth connected projective complex varieties, the
tensor product of the coefficient-transporting Novikov ring isomorphism `Φ` (fixing the formal variables,
as in `novikov_iso`) and the inverse Betti pullback intertwines the scalar-first restricted quantum Euler
operators of `Y` and `Y'` for compatible Euler data on both sides: `A` is the pullback of `A'`, the
ordered Hodge basis `φ` is the pullback of `φ'`, the cohomology basis `eb` is the `eB`-pullback of `eb'`,
and the shared degrees/indices agree. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.euler_operator_intertwining"]
theorem scalarFirstEulerOperator_iso_intertwining
    (Y Y' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    (A' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme)
    (hA' : IsAmple Y'.scheme A')
    (hA : IsAmple Y.scheme ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A'))
    (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (φ' : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y').1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hφ' : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y' p)),
      deg j = 2 * p ∧
        (φ' j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y'.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      ((singularCohomologyULiftEquiv ℂ (TopCat.of Y.analyticPoint) 0).symm
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hunit' : (φ' 0).val = DirectSum.of _ 0
      ((singularCohomologyULiftEquiv ℂ (TopCat.of Y'.analyticPoint) 0).symm
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y'.analyticPoint))))
    (hdeg2' : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg' : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (eb : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (eb' : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n))
    (eB : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n) ≃ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (heB : eB.toLinearMap = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over))))
    (hφ_val : ∀ j, (φ j).val =
      DirectSum.lmap (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
          (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ))
          (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) n).hom) (φ' j).val)
    (heb_val : ∀ j, eb j = eB (eb' j))
    (eCurve : ↥(effectiveNumericalCurveClasses Y.structureMap) ≃+
      ↥(effectiveNumericalCurveClasses Y'.structureMap))
    (heCurve :
      letI : CompactSpace Y.scheme := QuasiCompact.compactSpace_of_compactSpace Y.structureMap
      letI : CompactSpace Y'.scheme := QuasiCompact.compactSpace_of_compactSpace Y'.structureMap
      ∀ (x : Y.scheme) (hx : Order.height x = 1),
        ∃ (hx' : Order.height (e.hom.base x) = 1),
          ∀ (hmem : QuotientAddGroup.mk'
            (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
              (oneCyclePairing Y.structureMap L).ker)
            ((curveEquivalence Y.scheme).symm (Finsupp.single ⟨x, hx⟩ 1)) ∈
            effectiveNumericalCurveClasses Y.structureMap),
          (eCurve ⟨_, hmem⟩).1 =
            QuotientAddGroup.mk'
              (⨅ L' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme,
                (oneCyclePairing Y'.structureMap L').ker)
              ((curveEquivalence Y'.scheme).symm (Finsupp.single ⟨e.hom.base x, hx'⟩ 1)))
    (Φ : TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A')) ≃+*
      TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y'.structureMap))
        (energyOnEffectiveNumericalClasses Y'.structureMap A'))
    (hΦ_coeff : ∀ f β, (Φ f).coeff (eCurve β) = f.coeff β)
    (hΦ_single : ∀ β c, Φ (TauCeti.NovikovSeries.single β c) =
      TauCeti.NovikovSeries.single (eCurve β) c) :
    let A := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A'
    let I := Option {i : Fin (s + 1) // m < i.val}
    let RY := TauCeti.NovikovSeries (MvPowerSeries I ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let RY' := TauCeti.NovikovSeries (MvPowerSeries I ℂ)
      (↥(effectiveNumericalCurveClasses Y'.structureMap))
      (energyOnEffectiveNumericalClasses Y'.structureMap A')
    let VY := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
    let VY' := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n
    ∃ Ψ : (RY ⊗[ℂ] VY) ≃ₗ[ℂ] (RY' ⊗[ℂ] VY'),
      (∀ (r : RY) (v : VY), Ψ (r ⊗ₜ[ℂ] v) = Φ r ⊗ₜ[ℂ] eB.symm v) ∧
      (∀ y : RY ⊗[ℂ] VY,
        Ψ (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb y) =
          scalarFirstEulerOperator Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb' (Ψ y)) := by
  intro A I RY RY' VY VY'
  let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
    complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
  let eBetti := DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n eTop)
  obtain ⟨_, _, hULiftToBetti, _, _, _, hUnitBetti, _, _⟩ := hodgeTransport_of_iso Y Y' e he
  have hΦ_smul : ∀ (c : ℂ) (a : RY), Φ (c • a) = c • Φ a := by
    intro c a
    apply TauCeti.NovikovSeries.ext
    intro β'
    obtain ⟨β, rfl⟩ := eCurve.surjective β'
    rw [hΦ_coeff, TauCeti.NovikovSeries.coeff_smul, TauCeti.NovikovSeries.coeff_smul, hΦ_coeff]
  let ΦLin : RY ≃ₗ[ℂ] RY' :=
    { toEquiv := Φ.toEquiv
      map_add' := Φ.map_add
      map_smul' := hΦ_smul }
  let Ψ : (RY ⊗[ℂ] VY) ≃ₗ[ℂ] (RY' ⊗[ℂ] VY') := TensorProduct.congr ΦLin eB.symm
  let ΨNat : (VY ⊗[ℂ] RY) ≃ₗ[ℂ] (VY' ⊗[ℂ] RY') := TensorProduct.congr eB.symm ΦLin
  have hΨ_tmul : ∀ (r : RY) (v : VY), Ψ (r ⊗ₜ[ℂ] v) = Φ r ⊗ₜ[ℂ] eB.symm v :=
    fun r v => TensorProduct.congr_tmul ΦLin eB.symm r v
  have hΨNat_tmul : ∀ (v : VY) (r : RY), ΨNat (v ⊗ₜ[ℂ] r) = eB.symm v ⊗ₜ[ℂ] Φ r :=
    fun v r => TensorProduct.congr_tmul eB.symm ΦLin v r
  have hAlg :
      ∀ {R₁ R₂ V₁ V₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra ℂ R₁] [Algebra ℂ R₂]
        [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
        (Φ₀ : R₁ ≃+* R₂) (hΦ₀_smul : ∀ (c : ℂ) (a : R₁), Φ₀ (c • a) = c • Φ₀ a)
        (eB₀ : V₂ ≃ₗ[ℂ] V₁)
        (eb₁ : Module.Basis (Fin (L + 1)) ℂ V₁) (eb₂ : Module.Basis (Fin (L + 1)) ℂ V₂)
        (heb₀ : ∀ i, eb₁ i = eB₀ (eb₂ i)),
        let m₁ : Module R₁ (V₁ ⊗[ℂ] R₁) := (TensorProduct.comm ℂ R₁ V₁).symm.toAddEquiv.module R₁
        let m₂ : Module R₂ (V₂ ⊗[ℂ] R₂) := (TensorProduct.comm ℂ R₂ V₂).symm.toAddEquiv.module R₂
        let Φ₀Lin : R₁ ≃ₗ[ℂ] R₂ :=
          { toEquiv := Φ₀.toEquiv, map_add' := Φ₀.map_add, map_smul' := hΦ₀_smul }
        let Ψ₀L : (R₁ ⊗[ℂ] V₁) ≃ₗ[ℂ] (R₂ ⊗[ℂ] V₂) := TensorProduct.congr Φ₀Lin eB₀.symm
        let Ψ₀ : (V₁ ⊗[ℂ] R₁) ≃ₗ[ℂ] (V₂ ⊗[ℂ] R₂) := TensorProduct.congr eB₀.symm Φ₀Lin
        let f₁ : (V₁ ⊗[ℂ] R₁) ≃ₗ[R₁] (R₁ ⊗[ℂ] V₁) :=
          (TensorProduct.comm ℂ R₁ V₁).symm.toAddEquiv.linearEquiv R₁
        let f₂ : (V₂ ⊗[ℂ] R₂) ≃ₗ[R₂] (R₂ ⊗[ℂ] V₂) :=
          (TensorProduct.comm ℂ R₂ V₂).symm.toAddEquiv.linearEquiv R₂
        (∀ x : V₁ ⊗[ℂ] R₁, Ψ₀L (f₁ x) = f₂ (Ψ₀ x)) ∧
        (∀ y : R₁ ⊗[ℂ] V₁, Ψ₀ (f₁.symm y) = f₂.symm (Ψ₀L y)) ∧
        (∀ (r : R₁) (x : V₁ ⊗[ℂ] R₁), Ψ₀ (r • x) = Φ₀ r • Ψ₀ x) ∧
        (∀ (P₁ : (V₁ ⊗[ℂ] R₁) →ₗ[R₁] (V₁ ⊗[ℂ] R₁) →ₗ[R₁] (V₁ ⊗[ℂ] R₁))
           (P₂ : (V₂ ⊗[ℂ] R₂) →ₗ[R₂] (V₂ ⊗[ℂ] R₂) →ₗ[R₂] (V₂ ⊗[ℂ] R₂)),
           (∀ i j, Ψ₀ (P₁ (eb₁ i ⊗ₜ[ℂ] (1 : R₁)) (eb₁ j ⊗ₜ[ℂ] (1 : R₁))) =
             P₂ (eb₂ i ⊗ₜ[ℂ] (1 : R₂)) (eb₂ j ⊗ₜ[ℂ] (1 : R₂))) →
           ∀ x y, Ψ₀ (P₁ x y) = P₂ (Ψ₀ x) (Ψ₀ y)) := by
    intro R₁ R₂ V₁ V₂ _ _ _ _ _ _ _ _ Φ₀ hΦ₀_smul eB₀ eb₁ eb₂ heb₀ m₁ m₂ Φ₀Lin Ψ₀L Ψ₀ f₁ f₂
    have hΨ₀_tmul : ∀ (v : V₁) (r : R₁), Ψ₀ (v ⊗ₜ[ℂ] r) = eB₀.symm v ⊗ₜ[ℂ] Φ₀ r :=
      fun v r => TensorProduct.congr_tmul eB₀.symm Φ₀Lin v r
    have hΨ₀L_tmul : ∀ (r : R₁) (v : V₁), Ψ₀L (r ⊗ₜ[ℂ] v) = Φ₀ r ⊗ₜ[ℂ] eB₀.symm v :=
      fun r v => TensorProduct.congr_tmul Φ₀Lin eB₀.symm r v
    have hΨ₀L_smul : ∀ (r : R₁) (x : R₁ ⊗[ℂ] V₁), Ψ₀L (r • x) = Φ₀ r • Ψ₀L x := by
      intro r x
      induction x using TensorProduct.inductionOn with
      | tmul s v =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, hΨ₀L_tmul, hΨ₀L_tmul,
          TensorProduct.smul_tmul', smul_eq_mul, Φ₀.map_mul]
      | add x₁ x₂ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]
    have hΨ₀_flip : ∀ x : V₁ ⊗[ℂ] R₁, Ψ₀L (f₁ x) = f₂ (Ψ₀ x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul v r => exact hΨ₀L_tmul r v
      | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    have hΨ₀_flip_symm : ∀ y : R₁ ⊗[ℂ] V₁, Ψ₀ (f₁.symm y) = f₂.symm (Ψ₀L y) := fun y => by
      apply f₂.injective
      rw [f₂.apply_symm_apply, ← hΨ₀_flip, f₁.apply_symm_apply]
    have hΨ₀_smul : ∀ (r : R₁) (x : V₁ ⊗[ℂ] R₁), Ψ₀ (r • x) = Φ₀ r • Ψ₀ x := by
      intro r x
      apply f₂.injective
      rw [← hΨ₀_flip, f₁.map_smul, f₂.map_smul, hΨ₀L_smul, hΨ₀_flip]
    have htmul_expand : ∀ (v : V₁) (r : R₁),
        v ⊗ₜ[ℂ] r = ∑ i : Fin (L + 1), ((eb₁.repr v i) • r) • (eb₁ i ⊗ₜ[ℂ] (1 : R₁)) := by
      intro v r
      apply f₁.injective
      rw [map_sum f₁]
      change r ⊗ₜ[ℂ] v = _
      simp_rw [f₁.map_smul]
      change r ⊗ₜ[ℂ] v = ∑ i : Fin (L + 1), ((eb₁.repr v i) • r) • ((1 : R₁) ⊗ₜ[ℂ] eb₁ i)
      simp_rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      conv_lhs => rw [← eb₁.sum_repr v]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have htmul_one : ∀ (i : Fin (L + 1)),
        Ψ₀ (eb₁ i ⊗ₜ[ℂ] (1 : R₁)) = eb₂ i ⊗ₜ[ℂ] (1 : R₂) := by
      intro i
      rw [hΨ₀_tmul, Φ₀.map_one, heb₀ i, eB₀.symm_apply_apply]
    refine ⟨hΨ₀_flip, hΨ₀_flip_symm, hΨ₀_smul, fun P₁ P₂ hbasis x y => ?_⟩
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ ih₁ ih₂ =>
      rw [LinearMap.map_add, LinearMap.add_apply, map_add, map_add,
        LinearMap.map_add, LinearMap.add_apply, ih₁, ih₂]
    | tmul v r =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ ih₁ ih₂ =>
        rw [LinearMap.map_add, map_add, map_add, LinearMap.map_add, ih₁, ih₂]
      | tmul w t =>
        rw [htmul_expand v r, htmul_expand w t]
        rw [map_sum P₁, LinearMap.sum_apply, map_sum Ψ₀, map_sum Ψ₀,
          map_sum P₂, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.map_smul, LinearMap.smul_apply, hΨ₀_smul, hΨ₀_smul, htmul_one,
          LinearMap.map_smul, LinearMap.smul_apply]
        congr 1
        rw [map_sum (P₁ _), map_sum Ψ₀, map_sum Ψ₀, map_sum (P₂ _)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.map_smul, hΨ₀_smul, hΨ₀_smul, htmul_one, LinearMap.map_smul]
        congr 1
        exact hbasis i j
  obtain ⟨hΨ_flip, hΨNat_flip_symm, hΨNat_smul, hBilin_intertwine⟩ :=
    hAlg (R₁ := RY) (R₂ := RY') (V₁ := VY) (V₂ := VY') Φ hΦ_smul eB eb eb' heb_val
  -- Dual basis invariance
  have hPairing : ∀ x y, (canonicalPoincarePairing Y).1 (eBetti x) (eBetti y) =
      (canonicalPoincarePairing Y').1 x y :=
    canonicalPoincarePairing_iso_invariance Y Y' e he
  let BY := (canonicalPoincarePairing Y).1
  let hBY := (canonicalPoincarePairing Y).2
  let BY' := (canonicalPoincarePairing Y').1
  let hBY' := (canonicalPoincarePairing Y').2
  have hDual : ∀ k : Fin (L + 1),
      (BY.dualBasis hBY eb k) = eB (BY'.dualBasis hBY' eb' k) := by
    intro k
    have hdiff : BY (BY.dualBasis hBY eb k - eB (BY'.dualBasis hBY' eb' k)) = 0 := by
      apply eb.ext
      intro j
      simp only [map_sub, LinearMap.sub_apply, LinearMap.zero_apply]
      have h1 : BY (BY.dualBasis hBY eb k) (eb j) = if j = k then (1 : ℂ) else 0 :=
        LinearMap.BilinForm.apply_dualBasis_left hBY eb k j
      have hB1 : eB (BY'.dualBasis hBY' eb' k) = eBetti (BY'.dualBasis hBY' eb' k) :=
        LinearMap.congr_fun heB (BY'.dualBasis hBY' eb' k)
      have hB2 : eb j = eBetti (eb' j) := (heb_val j).trans (LinearMap.congr_fun heB (eb' j))
      have h2 : BY (eB (BY'.dualBasis hBY' eb' k)) (eb j) =
          BY' (BY'.dualBasis hBY' eb' k) (eb' j) := by
        rw [hB2, hB1]
        exact hPairing (BY'.dualBasis hBY' eb' k) (eb' j)
      have h3 : BY' (BY'.dualBasis hBY' eb' k) (eb' j) = if j = k then (1 : ℂ) else 0 :=
        LinearMap.BilinForm.apply_dualBasis_left hBY' eb' k j
      rw [h1, h2, h3, sub_self]
    have hzero : BY.dualBasis hBY eb k - eB (BY'.dualBasis hBY' eb' k) = 0 :=
      hBY.1 _ (fun y => by rw [hdiff]; rfl)
    exact sub_eq_zero.mp hzero
  -- Restricted product intertwining
  have hProd_basis : ∀ (i j : Fin (L + 1)),
      ΨNat (restrictedProduct Y A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb
          (eb i ⊗ₜ[ℂ] (1 : RY)) (eb j ⊗ₜ[ℂ] (1 : RY))) =
        restrictedProduct Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb'
          (eb' i ⊗ₜ[ℂ] (1 : RY')) (eb' j ⊗ₜ[ℂ] (1 : RY')) := by
    intro i j
    unfold restrictedProduct restrictedProductValue
    rw [restrictedFiniteDualProduct_basis, restrictedFiniteDualProduct_basis]
    rw [map_sum ΨNat]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΨNat_smul, hΨNat_tmul, Φ.map_one]
    simp_rw [Module.Basis.constr_basis]
    have hi : eb i = eBetti (eb' i) := (heb_val i).trans (LinearMap.congr_fun heB (eb' i))
    have hj : eb j = eBetti (eb' j) := (heb_val j).trans (LinearMap.congr_fun heB (eb' j))
    have hk : eb k = eBetti (eb' k) := (heb_val k).trans (LinearMap.congr_fun heB (eb' k))
    rw [hi, hj, hk, restrictedCorrelatorSeries_iso_invariance Y Y' e he A' hA' hA s m φ φ'
        hφ_val eCurve heCurve Φ hΦ_coeff, hDual k, eB.symm_apply_apply]
  have hProd : ∀ (x y : VY ⊗[ℂ] RY),
      ΨNat (restrictedProduct Y A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb x y) =
        restrictedProduct Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb'
          (ΨNat x) (ΨNat y) :=
    hBilin_intertwine
      (restrictedProduct Y A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb)
      (restrictedProduct Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb')
      hProd_basis
  -- Restricted Euler class invariance
  have hEulerClass :
      ΨNat (restrictedEulerClass Y A s m φ deg) =
        restrictedEulerClass Y' A' s m φ' deg := by
    unfold restrictedEulerClass
    rw [ΨNat.map_add, ΨNat.map_add, map_sum ΨNat, hΨNat_tmul, hΨNat_tmul, Φ.map_one]
    simp_rw [hΨNat_tmul]
    have hChern : eB.symm (DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r) 2
        (complexifiedTangentChernClass Y)) =
        DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) r) 2
          (complexifiedTangentChernClass Y') := by
      apply eB.injective
      rw [eB.apply_symm_apply]
      refine ((LinearMap.congr_fun heB _).trans ?_).symm
      exact (DirectSum.lmap_of (fun n => Singular.cohomologyMap ℂ n eTop) 2
        (complexifiedTangentChernClass Y')).trans
        (congrArg _ (complexifiedTangentChernClass_iso_invariance Y Y' e he))
    have hUnitE : eB.symm (DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r) 0
        (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y.over)))) =
        DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) r) 0
          (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y'.over))) := by
      apply eB.injective
      rw [eB.apply_symm_apply]
      refine ((LinearMap.congr_fun heB _).trans ?_).symm
      exact (DirectSum.lmap_of (fun n => Singular.cohomologyMap ℂ n eTop) 0
        (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y'.over)))).trans
        (congrArg _ hUnitBetti)
    have hu : Φ (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none)) =
        TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none) := by
      rw [hΦ_single, eCurve.map_zero]
    have ht : ∀ i : {i : Fin (s + 1) // m < i.val},
        Φ (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some i))) =
        TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some i)) := by
      intro i
      rw [hΦ_single, eCurve.map_zero]
    rw [hChern, hUnitE, hu]
    refine congrArg (fun z : VY' ⊗[ℂ] RY' => _ + z) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΦ_smul, ht i]
    refine congrArg (fun v : VY' => v ⊗ₜ[ℂ] _) ?_
    apply eB.injective
    rw [eB.apply_symm_apply]
    have htoY : ∀ a, DirectSum.congrLinearEquiv (fun r =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans
          (((Iso.refl _).trans
            ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ)
                (TopCat.of (ComplexPoint Y.over))))).toLinearEquiv)) a =
        complexPointULiftToBetti Y.over a := fun a => ulift_total_comparison_eq Y a
    have htoY' : ∀ a, DirectSum.congrLinearEquiv (fun r =>
        (actualComplexPointSingularCohomologyULiftIso Y'.over ℂ r).toLinearEquiv.trans
          (((Iso.refl _).trans
            ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ)
                (TopCat.of (ComplexPoint Y'.over))))).toLinearEquiv)) a =
        complexPointULiftToBetti Y'.over a := fun a => ulift_total_comparison_eq Y' a
    rw [htoY, htoY', hφ_val i.1]
    exact (hULiftToBetti (φ' i.1).val).trans (LinearMap.congr_fun heB _).symm
  -- Intertwining of scalarFirstEulerOperator
  refine ⟨Ψ, hΨ_tmul, fun y => ?_⟩
  unfold scalarFirstEulerOperator restrictedQuantumEulerOperator
  simp only [LinearEquiv.conj_apply_apply]
  exact (hΨ_flip _).trans (congrArg _ ((hProd _ _).trans (by rw [hEulerClass, hΨNat_flip_symm])))

end HodgeAtoms
