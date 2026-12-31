module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

local notation "HC" => fun (B : TopCat) (q : ℕ) =>
  (B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)

/-- A degreewise complex formula for the exceptional map on rational classes extends to
every complex class, also after pulling back from a smooth projective model of the center. -/
theorem blowupDecompositionMapComponents_snd_baseChange_lof
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (C : SmoothProjectiveComplexVariety) (l : Fin (r - 1)) (q t : ℕ)
    (ht : t = 2 * l.val + q + 2) :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let TC := TopCat.of (ComplexPoint C.over)
    let TZ := TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    let TB := TopCat.of (ComplexPoint Xt.over)
    letI : IsProjective X.over.hom := X.projective
    ∀ (f : TZ ⟶ TC) (G : HC TZ q →ₗ[ℂ] HC TB t),
    (∀ β : Cohomology ℚ TZ q,
      rationalToComplexComparison TB t
        (blowupDecompositionExceptional X.over.hom n r I hr hrn l.val t (by omega)
          (Eq.mp (congrArg (fun d => (Cohomology ℚ TZ d : Type))
            (show q = t - 2 * l.val - 2 by omega)) β)) =
        G (rationalToComplexComparison TZ q β)) →
    ∀ x : HC TC q,
      let F := (blowupDecompositionMapComponents X.over.hom n r I hr hrn).2 l ∘ₗ
        DirectSum.lmap (fun d => cohomologyMap ℚ d f)
      complexBettiToTauCeti TB (eulerBettiComparison Xt
        (F.baseChange ℂ ((eulerBettiComparison C).symm
          ((complexBettiToTauCeti TC).symm (DirectSum.of _ q x))))) =
        DirectSum.of _ t (G ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
          (k := ℂ) (M := ModuleCat.of ℂ ℂ) f q).hom x)) := by
  have ht' : t = q + 2 * l.val + 2 := by omega
  subst ht'
  intro Xt TC TZ TB f G hG x F
  let : IsProjective X.over.hom := X.projective
  let P := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) f q).hom
  let E := (eulerBettiComparison C).trans (complexBettiToTauCeti TC)
  let B := (eulerBettiComparison Xt).trans (complexBettiToTauCeti TB)
  let t := q + 2 * l.val + 2
  have phi (Y : SmoothProjectiveComplexVariety) (d : ℕ)
      (a : Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) d) :
      eulerBettiRationalPhi Y (DirectSum.of _ d a) =
        DirectSum.of _ d (rationalToComplexComparison _ d a) := by
    refine DFinsupp.ext fun j => ?_
    rw [eulerBettiRationalPhi_apply]
    by_cases h : j = d
    · subst j
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same, rationalToComplexComparison_apply]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero, map_zero]
  have castEq (a b : ℕ) (e : a = b) (y : Cohomology ℚ TZ a) :
      (eqToIso (congrArg (Cohomology ℚ TZ) e)).toLinearEquiv y =
        Eq.mp (congrArg (fun d => (Cohomology ℚ TZ d : Type)) e) y := by
    subst b
    rfl
  have rat (a : Cohomology ℚ TC q) :
      eulerBettiRationalPhi Xt (F (DirectSum.of _ q a)) =
        DirectSum.of _ t (G (P (rationalToComplexComparison TC q a))) := by
    have hn : P (rationalToComplexComparison TC q a) =
        rationalToComplexComparison TZ q (cohomologyMap ℚ q f a) := by
      rw [rationalToComplexComparison_apply, rationalToComplexComparison_apply,
        rationalCochainModelComparison_naturality]
      exact rationalToComplexCohomology_naturality f q _
    have hd := LinearMap.congr_fun
      (blowupDecompositionMapComponents_snd_lof X.over.hom n r I hr hrn l q)
      (cohomologyMap ℚ q f a)
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearEquiv.coe_toLinearMap] at hd
    rw [hn, ← hG, LinearMap.comp_apply, DirectSum.lmap_of, hd, castEq q (t - 2 * l.val - 2) (by unfold t; omega)]
    exact phi Xt t _
  have lift (u : ℂ ⊗[ℚ] ⨁ d : ℕ, (Cohomology ℚ TC d : Type)) :
      B (F.baseChange ℂ (E.symm (DirectSum.of _ q (E u q)))) =
        DirectSum.of _ t (G (P (E u q))) := by
    induction u using TensorProduct.inductionOn with
    | add u v hu hv =>
      have hadd : E (u + v) q = E u q + E v q := by
        rw [map_add]
        rfl
      rw [hadd]
      simp only [map_add]
      exact (map_add B (F.baseChange ℂ (E.symm (DirectSum.of _ q (E u q))))
        (F.baseChange ℂ (E.symm (DirectSum.of _ q (E v q))))).trans
          (congrArg₂ (· + ·) hu hv)
    | tmul c w =>
      have he : E (c ⊗ₜ[ℚ] w) q = c • rationalToComplexComparison TC q (w q) := by
        rw [LinearEquiv.trans_apply, complexBettiToTauCeti_eulerBettiComparison_tmul,
          DFinsupp.smul_apply, eulerBettiRationalPhi_apply, rationalToComplexComparison_apply]
      have hi : DirectSum.of _ q (c • rationalToComplexComparison TC q (w q)) =
          E (c ⊗ₜ[ℚ] DirectSum.of _ q (w q)) := by
        rw [LinearEquiv.trans_apply, complexBettiToTauCeti_eulerBettiComparison_tmul,
          phi, DirectSum.of_smul]
      have hb : B (c ⊗ₜ[ℚ] F (DirectSum.of _ q (w q))) =
          c • DirectSum.of _ t (G (P (rationalToComplexComparison TC q (w q)))) := by
        rw [← rat]
        exact complexBettiToTauCeti_eulerBettiComparison_tmul Xt c _
      rw [he, hi, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
        map_smul P, map_smul G, DirectSum.of_smul]
      exact hb
  have hx := lift (E.symm (DirectSum.of _ q x))
  rw [LinearEquiv.apply_symm_apply, DirectSum.of_eq_same] at hx
  exact hx

end HodgeAtoms
