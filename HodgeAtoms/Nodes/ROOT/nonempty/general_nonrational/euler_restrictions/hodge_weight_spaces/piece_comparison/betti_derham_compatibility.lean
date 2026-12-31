module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

@[expose] public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

/-- The total Betti coefficient comparison followed by the degreewise lifted-complex comparison
agrees with the canonical total rational Betti-to-de Rham comparison. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison.betti_derham_compatibility"]
theorem hodgeWeightSpaces_bettiDeRhamCompatibility (Y : SmoothProjectiveComplexVariety) :
    let T := TopCat.of Y.analyticPoint
    let H : Type := ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
      (cochainModelComparison ℚ T k).toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
    let e : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (liftRational.baseChange ℚ ℂ _ _).trans
        (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
    let beta := DirectSum.congrLinearEquiv fun k : ℕ =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.trans
        (singularToDeRhamComparison Y.over k)
    beta.toLinearMap.comp e.toLinearMap = TwistInvariance.totalBettiToDeRham Y.over := by
  intro T H HC liftRational e beta
  classical
  let _ : ∀ n : ℕ, Module ℚ (HC n) :=
    fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  let j := fun n : ℕ => (rationalToComplexBettiCoefficients T).1.2.1 n |>.hom
  let U : TopCat := TopCat.of (ComplexPoint Y.over)
  have hULiftU (n : ℕ) :
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ n).toLinearEquiv.trans
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ U).1).symm).toLinearEquiv) =
        LinearEquiv.refl ℂ _ := by
    have hactualU (n : ℕ) :
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ n).toLinearEquiv =
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ U).1).toLinearEquiv) := by
      rfl
    rw [hactualU]
    exact LinearEquiv.self_trans_symm _
  let rk : ∀ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type) ≃ₗ[ℚ]
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op U) : Type) := fun k =>
    (cochainModelComparison ℚ T k).toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
  have abstr1 : ∀ {M₁ M₂ M₃ M₄ : Type} {M₅ : Type 1} {_ : AddCommGroup M₁} {_ : Module ℂ M₁}
      {_ : AddCommGroup M₂} {_ : Module ℂ M₂} {_ : AddCommGroup M₃} {_ : Module ℂ M₃}
      {_ : AddCommGroup M₄} {_ : Module ℂ M₄} {_ : AddCommGroup M₅} {_ : Module ℂ M₅}
      (a : M₁ ≃ₗ[ℂ] M₂) (b : M₂ ≃ₗ[ℂ] M₁) (s : M₃ ≃ₗ[ℂ] M₁) (t : M₃ ≃ₗ[ℂ] M₄)
      (u : M₄ ≃ₗ[ℂ] M₅) (w : M₁) (v : M₃),
      b (a w) = w → s v = w → (b.trans (s.symm.trans (t.trans u))) (a w) = u (t v) := by
    intro M₁ M₂ M₃ M₄ M₅ _ _ _ _ _ _ _ _ _ _ a b s t u w v hb hs
    simp only [LinearEquiv.trans_apply, hb]
    rw [← hs, LinearEquiv.symm_apply_apply]
  have abstr2 : ∀ {P R : Type} {D : Type 1} {_ : AddCommGroup P} {_ : Module ℚ P} {_ : AddCommGroup R}
      {_ : Module ℚ R} {_ : AddCommGroup D} {_ : Module ℂ D} {_ : Module ℚ D}
      {_ : IsScalarTower ℚ ℂ D}
      (t₀ : P ≃ₗ[ℚ] R) (f : R →ₗ[ℚ] D) (hf : Function.Bijective (f.liftBaseChange ℂ))
      (c : ℂ) (q : P) (r : R), t₀ q = r →
      LinearEquiv.ofBijective (f.liftBaseChange ℂ) hf ((t₀.baseChange ℚ ℂ P R) (c ⊗ₜ q)) =
        c • f r := by
    intro P R D _ _ _ _ _ _ _ _ t₀ f hf c q r h
    subst h
    simp [LinearMap.liftBaseChange_tmul]
  apply TensorProduct.AlgebraTensorModule.ext
  intro c x
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
      simp only [TensorProduct.tmul_add, LinearMap.map_add]
      rw [hx, hy]
  | of k x =>
      have hcoeff :
          e (c ⊗ₜ[ℚ] DirectSum.of (fun n : ℕ => AlgebraicTopology.Singular.Cohomology ℚ T n) k x) =
            c • DirectSum.lmap j
              (liftRational (DirectSum.of (fun n : ℕ => AlgebraicTopology.Singular.Cohomology ℚ T n) k x)) := by
        dsimp only [e]
        rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
        exact (smoothProjectiveTotalBettiCoefficientComparison Y.over).2 c _
      rw [LinearMap.comp_apply]
      change beta (e _) = _
      rw [hcoeff]
      have hlift_of : ∀ k x, liftRational
            (DirectSum.of (fun n : ℕ => AlgebraicTopology.Singular.Cohomology ℚ T n) k x) =
          DirectSum.lof ℚ ℕ (fun k : ℕ => ((TauCeti.singularCohomologyFunctor
            (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj
            (Opposite.op ↧(ComplexPoint Y.over)))) k (rk k x) := by
        intro k x
        simp [liftRational, rk, DirectSum.coe_congrLinearEquiv, DirectSum.lof_eq_of]
      simp only [beta, DirectSum.coe_congrLinearEquiv, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hlift_of]
      erw [← DirectSum.lof_eq_of ℚ, TwistInvariance.totalBettiToDeRham_tmul_lof]
      erw [DirectSum.lmap_lof]
      erw [← LinearMap.map_smul (DirectSum.lof ℂ ℕ HC k), DirectSum.lmap_lof]
      congr 1
      rw [LinearEquiv.coe_coe, LinearEquiv.trans_apply]
      simp only [singularToDeRhamComparison_eq]
      refine (abstr1 _ _ _ _ _ _ (c ⊗ₜ[ℚ] (rk k x)) ?_ ?_).trans ?_
      · exact LinearEquiv.congr_fun (hULiftU k) _
      · rfl
      · refine abstr2 _ _ _ c _ _ ?_
        have hQ : (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv =
            ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
              (singularCochainULiftIso ℚ U).1).toLinearEquiv := rfl
        have hB : (cochainModelComparison ℚ T k).toLinearEquiv =
            ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
              (bettiHcCochainIso ℚ T)).toLinearEquiv.symm := rfl
        have hrk : rk k x =
            (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
              (bettiHcCochainIso ℚ T)).toLinearEquiv.symm.trans
              (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv.symm) x := rfl
        rw [hrk, hQ]
        let eU := ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℚ U).1).toLinearEquiv
        let eT := ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (bettiHcCochainIso ℚ T)).toLinearEquiv
        have h1 : eT (eU (eU.symm (eT.symm x))) = x := by
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        let _ : ∀ V : TopologicalSpace.Opens (ComplexPoint Y.over), ParacompactSpace V :=
          fun V => ComplexPoint.openParacompactSpace Y.over V
        exact congrArg (ComplexPoint.rationalCohomologyLinearEquivSingularCohomology Y.over k).symm h1

end HodgeAtoms
