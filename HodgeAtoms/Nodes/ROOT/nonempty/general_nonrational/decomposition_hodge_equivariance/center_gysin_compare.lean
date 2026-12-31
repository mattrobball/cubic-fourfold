module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.gysin_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.gysin_cast_degrees

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

/-- Rational-to-complex comparison of the exceptional blowup decomposition component is the
complex Betti oriented Gysin pushforward of the complex cup of the exceptional hyperplane
power with the pulled-back center class. -/
theorem rationalToComplexComparison_blowupDecompositionExceptional
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (l : Fin (r - 1)) (q : ℕ)
    (β : Cohomology ℚ
      (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) q) :
    let YX := Over.mk X.over.hom
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let YD := Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.over.hom)
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective YX.hom := X.projective
    letI : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
    letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_exceptional X.over.hom n r I hrn
    letI : IsProjective YD.hom :=
      closedSubscheme_isProjective ℂ YB.hom I.exceptionalDivisor.subschemeι
    letI : T2Space (ComplexPoint YD) := IsProjective.complexPoint_t2Space
    letI : CompactSpace (ComplexPoint YD) := IsProjective.complexPoint_compactSpace
    letI : T2Space (ComplexPoint YB) := IsProjective.complexPoint_t2Space
    letI : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace
    letI : SecondCountableTopology (ComplexPoint YD) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin (n - 1) → ℂ) (ComplexPoint YD)
    letI : SecondCountableTopology (ComplexPoint YB) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ) (ComplexPoint YB)
    let nD := 2 * (n - 1)
    let nB := 2 * n
    let orientedD := complexChartTauOrientation (n - 1) (ComplexPoint YD)
    let orientedB := complexChartTauOrientation n (ComplexPoint YB)
    letI : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := orientedD.choose
    letI : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB) := orientedB.choose
    let oD := orientedD.choose_spec.choose
    let oB := orientedB.choose_spec.choose
    let TD := TopCat.of (ComplexPoint YD)
    let TB := TopCat.of (ComplexPoint YB)
    let TZ := TopCat.of (ComplexPoint YZ)
    let jTop : TD ⟶ TB :=
      TopCat.ofHom (Point.continuousMap
        (Over.homMk I.exceptionalDivisor.subschemeι rfl : YD ⟶ YB))
    let πScheme := (I.comapIso I.blowUpπ).hom ≫
      Limits.pullback.snd I.blowUpπ I.subschemeι
    let π : YD ⟶ YZ := Over.homMk πScheme (by
      change πScheme ≫ I.subschemeι ≫ X.over.hom =
        I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.over.hom
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      simp [πScheme, Scheme.IdealSheafData.exceptionalDivisor])
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap π)
    let pDec : Cohomology ℚ TD 2 :=
      integralToRationalCohomology TD 2
        (algebraicLineBundleFirstChernClass YD (n - 1)
          (cartierDivisorRestrictedBundle I.exceptionalDivisor
            (blowupExceptionalDivisor_isEffectiveCartier I)))
    let t := 2 * l.val + q + 2
    let β' : Cohomology ℚ TZ (t - 2 * l.val - 2) :=
      Eq.mp (congrArg (fun d => (Cohomology ℚ TZ d : Type))
        (show q = t - 2 * l.val - 2 by omega)) β
    ∀ pC : (TD).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      pC = rationalToComplexComparison TD 2 pDec →
      rationalToComplexComparison TB t
          (blowupDecompositionExceptional X.over.hom n r I hr hrn l.val t
            (by omega) β') =
        bettiOrientedGysinPushforward ℂ nD nB (ComplexPoint YD) (ComplexPoint YB)
          oD oB jTop (2 * l.val + q) t (by omega)
          ((TD).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
            (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * l.val) q (2 * l.val + q) rfl
            ((singularCohomologyCupPower TD pC).val l.val)
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) πTop q).hom
              (rationalToComplexComparison TZ q β))) := by
  intro YX YZ YD YB nD nB orientedD orientedB oD oB TD TB TZ jTop πScheme π πTop
    pDec t β' pC hpC
  let : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  let : IsProjective X.over.hom := X.projective
  let : IsProjective YX.hom := X.projective
  let : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
  let : SmoothOfRelativeDimension (n - 1) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional X.over.hom n r I hrn
  let : IsProjective YD.hom :=
    closedSubscheme_isProjective ℂ YB.hom I.exceptionalDivisor.subschemeι
  let : T2Space (ComplexPoint YD) := IsProjective.complexPoint_t2Space
  let : CompactSpace (ComplexPoint YD) := IsProjective.complexPoint_compactSpace
  let : T2Space (ComplexPoint YB) := IsProjective.complexPoint_t2Space
  let : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace
  let : SecondCountableTopology (ComplexPoint YD) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (n - 1) → ℂ) (ComplexPoint YD)
  let : SecondCountableTopology (ComplexPoint YB) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ) (ComplexPoint YB)
  let : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := orientedD.choose
  let : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB) := orientedB.choose
  rw [blowupDecompositionExceptional_eq X.over.hom n r I hr hrn l.val t (by omega)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [complexOrientedGysinPushforward_cast_degrees]
  all_goals try omega
  rw [rationalToComplexComparison_complexOrientedGysinPushforwardNat]
  simp only [CategoryTheory.Iso.refl_trans, compD_eq_cochainModelComparison_symm,
    CategoryTheory.Iso.toLinearEquiv_apply]
  rw [compD_eq_cochainModelComparison_symm ℚ TD 2]
  rw [CategoryTheory.Iso.refl_trans]
  rw [rationalToComplexComparison_apply]
  simp only [CategoryTheory.Iso.symm_hom]
  rw [CategoryTheory.Iso.inv_hom_id_apply
    (cochainModelComparison ℚ TD (2 * l.val + (t - 2 * l.val - 2)))]
  have hcup : ∀ (p r : ℕ)
      (α : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (β : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r),
      rationalToComplexCohomology TD (p + r)
          (TD.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
            p r (p + r) rfl α β) =
        TD.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          p r (p + r) rfl (rationalToComplexCohomology TD p α)
            (rationalToComplexCohomology TD r β) := by
    intro p r α β
    have h := (rationalToComplex_pullback_cup_unit (𝟙 TD)).2.1 p r α β
    simp only [rationalToComplexCohomology_apply]
    change @Eq (TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + r)) _ _ at h
    exact h
  have hnat : ∀ {A B : TopCat.{0}} (f : A ⟶ B) (n : ℕ) (x : Cohomology ℚ B n),
      rationalToComplexComparison A n (cohomologyMap ℚ n f x) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) f n).hom (rationalToComplexComparison B n x) := by
    intro A B f n x
    simp only [rationalToComplexComparison_apply]
    rw [rationalCochainModelComparison_naturality]
    exact (rationalToComplexCohomology_naturality f n _).symm
  have hcd : ∀ (j : ℕ) (y : Cohomology ℚ TD j),
      (cochainModelComparison ℚ TD j).symm.toLinearEquiv.symm y =
        (cochainModelComparison ℚ TD j).hom.hom y := by
    intro j y
    rw [CategoryTheory.Iso.toLinearEquiv_symm]
    rfl
  have h2 : rationalToComplexCohomology TD 2
      ((cochainModelComparison ℚ TD 2).hom.hom pDec) = pC := by
    rw [← rationalToComplexComparison_apply]
    exact hpC.symm
  have hpow : ∀ (r : ℕ),
      rationalToComplexCohomology TD (2 * r)
        ((singularCohomologyCupPower TD
          ((cochainModelComparison ℚ TD 2).symm.toLinearEquiv.symm pDec)).val r) =
        (singularCohomologyCupPower TD pC).val r := by
    intro r
    rw [hcd 2 pDec]
    rw [rationalToComplexCohomology_singularCohomologyCupPower TD _ r, h2]
  have hpi : (TopCat.ofHom (Point.continuousMap
      (masterExceptionalProj (Over.mk X.over.hom) I))) = πTop := by
    rfl
  have hkey : ∀ (s t : ℕ) (hst : 2 * l.val + s + 2 = t) (hsq : s = q),
      bettiOrientedGysinPushforward ℂ nD nB (ComplexPoint YD) (ComplexPoint YB)
        oD oB jTop (2 * l.val + s) t (by omega)
        (rationalToComplexCohomology TD (2 * l.val + s)
          (TD.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
            (2 * l.val) s (2 * l.val + s) rfl
            ((singularCohomologyCupPower TD
              ((cochainModelComparison ℚ TD 2).symm.toLinearEquiv.symm pDec)).val l.val)
            ((cochainModelComparison ℚ TD s).symm.toLinearEquiv.symm
              (cohomologyMap ℚ s (TopCat.ofHom (Point.continuousMap
                (masterExceptionalProj (Over.mk X.over.hom) I)))
                (Eq.mp (congrArg (fun j => (Cohomology ℚ TZ j : Type)) hsq.symm) β))))) =
      bettiOrientedGysinPushforward ℂ nD nB (ComplexPoint YD) (ComplexPoint YB)
        oD oB jTop (2 * l.val + q) t (by omega)
        (TD.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * l.val) q (2 * l.val + q) rfl
          ((singularCohomologyCupPower TD pC).val l.val)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) πTop q).hom
            (rationalToComplexComparison TZ q β))) := by
    intro s t hst hsq
    subst s
    subst t
    rw [hpi]
    rw [hcup (2 * l.val) q]
    rw [hpow l.val]
    rw [hcd q]
    rw [← rationalToComplexComparison_apply]
    rw [hnat]
    rfl
  exact hkey (t - 2 * l.val - 2) t (by omega) (by omega)

end HodgeAtoms
