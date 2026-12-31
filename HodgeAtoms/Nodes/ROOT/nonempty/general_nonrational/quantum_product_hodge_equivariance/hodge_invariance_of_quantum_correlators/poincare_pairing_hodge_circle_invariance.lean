module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.ModelTheory.Basic
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.Topology.Instances.ENat
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

/-- Complexified invariance `D.complexWeightAction` from real invariance of a rational
bilinear form's real base change under `CircleAction.circle_action D`, via the tower
identification `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] H) ≃ ℂ ⊗[ℚ] H`. -/
private theorem complexInvarianceFromRealInvariance
    {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (B_Q_form : LinearMap.BilinForm ℚ H)
    (D : RationalHodgeStructure H)
    (hR : ∀ (z : Circle) (x y : ℝ ⊗[ℚ] H),
      LinearMap.BilinForm.baseChange ℝ B_Q_form
          (CircleAction.circle_action D z x) (CircleAction.circle_action D z y) =
        LinearMap.BilinForm.baseChange ℝ B_Q_form x y)
    (z : Circle) (α β : ℂ ⊗[ℚ] H) :
    LinearMap.BilinForm.baseChange ℂ B_Q_form (D.complexWeightAction z α)
        (D.complexWeightAction z β) =
      LinearMap.BilinForm.baseChange ℂ B_Q_form α β := by
  have hsmulℝ : ∀ (r : ℝ) (y : H), r ⊗ₜ[ℚ] y = r • (1 ⊗ₜ[ℚ] y) := fun r y => by
    simp [TensorProduct.smul_tmul']
  have hsmulℂ : ∀ (c : ℂ) (y : H), c ⊗ₜ[ℚ] y = c • (1 ⊗ₜ[ℚ] y) := fun c y => by
    simp [TensorProduct.smul_tmul']
  have hcancel : ∀ (c : ℂ) (x : ℝ ⊗[ℚ] H),
      TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (c ⊗ₜ[ℝ] x) =
        c • TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x) := by
    intro c x
    rw [← map_smul]
    congr 1
    simp [TensorProduct.smul_tmul']
  have hB' : ∀ (z : Circle) (x : ℝ ⊗[ℚ] H),
      D.complexWeightAction z
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x)) =
        TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H
          (1 ⊗ₜ[ℝ] (CircleAction.circle_action D z x)) := by
    intro z x
    rw [(CircleAction.circle_action_complexification D).1 x,
        ← CircleAction.circle_action_apply,
        (CircleAction.circle_action_complexification D).1 (CircleAction.circle_action D z x)]
  have hA : ∀ x x' : ℝ ⊗[ℚ] H,
      LinearMap.BilinForm.baseChange ℂ B_Q_form
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x))
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x')) =
        (LinearMap.BilinForm.baseChange ℝ B_Q_form x x' : ℂ) := by
    have hA1 : ∀ (y : H) (x' : ℝ ⊗[ℚ] H),
        LinearMap.BilinForm.baseChange ℂ B_Q_form (1 ⊗ₜ[ℚ] y)
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x')) =
          (LinearMap.BilinForm.baseChange ℝ B_Q_form (1 ⊗ₜ[ℚ] y) x' : ℂ) := by
      intro y x'
      induction x' using TensorProduct.inductionOn with
      | tmul r' h' =>
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]
        simp only [one_mul]
        rw [RCLike.real_smul_eq_coe_mul, mul_one]
        rw [← map_rat_smul (algebraMap ℝ ℂ) (B_Q_form y h') r']
        rfl
      | add x1 x2 ih1 ih2 =>
        simp only [TensorProduct.tmul_add, map_add, ih1, ih2, Complex.ofReal_add]
    intro x x'
    induction x using TensorProduct.inductionOn with
    | tmul r y =>
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, hsmulℂ (r • (1 : ℂ)) y,
        map_smul, LinearMap.smul_apply]
      have e := hA1 y x'
      rw [e, hsmulℝ r y, map_smul, LinearMap.smul_apply, RCLike.real_smul_eq_coe_mul, mul_one,
        smul_eq_mul, smul_eq_mul]
      exact (RCLike.ofReal_mul r _).symm
    | add x1 x2 ih1 ih2 =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ih1, ih2,
        Complex.ofReal_add]
  have hpure : ∀ (z : Circle) (x x' : ℝ ⊗[ℚ] H),
      LinearMap.BilinForm.baseChange ℂ B_Q_form
          (D.complexWeightAction z
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x)))
          (D.complexWeightAction z
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x'))) =
        LinearMap.BilinForm.baseChange ℂ B_Q_form
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x))
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x')) := by
    intro z x x'
    have e1 := hA (CircleAction.circle_action D z x) (CircleAction.circle_action D z x')
    have e2 := hA x x'
    rw [hB' z x, hB' z x', e1, e2, hR z x x']
  have Q : ∀ (z : Circle) (u v : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] H)),
      LinearMap.BilinForm.baseChange ℂ B_Q_form
          (D.complexWeightAction z
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H u))
          (D.complexWeightAction z
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H v)) =
        LinearMap.BilinForm.baseChange ℂ B_Q_form
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H u)
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H v) := by
    intro z u
    induction u using TensorProduct.inductionOn with
    | tmul c x =>
      intro v
      have hexp : ∀ v : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] H),
          LinearMap.BilinForm.baseChange ℂ B_Q_form
              (D.complexWeightAction z
                (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x)))
              (D.complexWeightAction z
                (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H v)) =
            LinearMap.BilinForm.baseChange ℂ B_Q_form
              (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x))
              (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H v) := by
        intro v
        induction v using TensorProduct.inductionOn with
        | tmul c' x' =>
          simp only [hcancel c' x', map_smul]
          rw [hpure z x x']
        | add v1 v2 ih1 ih2 => simp only [map_add, ih1, ih2]
      rw [hcancel c x]
      simp only [map_smul, LinearMap.smul_apply]
      exact congrArg (fun t : ℂ => c • t) (hexp v)
    | add u1 u2 ih1 ih2 =>
      intro v; simp only [map_add, LinearMap.add_apply, ih1 v, ih2 v]
  obtain ⟨u, hu⟩ : ∃ u : (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] H)),
      TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H u = α :=
    ⟨(TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm α,
      LinearEquiv.apply_symm_apply _ α⟩
  obtain ⟨v, hv⟩ : ∃ v : (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] H)),
      TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H v = β :=
    ⟨(TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm β,
      LinearEquiv.apply_symm_apply _ β⟩
  subst hu; subst hv
  exact Q z u v

/-- For a smooth connected projective variety `Y` over `ℂ`, the rational Poincaré pairing
`B_Q(α, β) = ∫_Y α ∪ β` on `H = H^*(Y(ℂ), ℚ)` is `ℚ`-bilinear. There is a rational Hodge
structure on `H` whose `(p, q)` pieces are transported from `H^{p,q}(Y(ℂ))`, and the
`ℂ`-bilinear scalar extension `(B_Q)_ℂ` is invariant under its complexified Hodge circle action
`D.complexWeightAction` on `ℂ ⊗[ℚ] H`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance"]
theorem poincare_pairing_hodge_circle_invariance
    (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom]
    [ConnectedSpace Y.left] :
    let X := ComplexPoint Y
    let T : TopCat.{0} := TopCat.of X
    letI : Smooth Y.hom :=
      SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
    letI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ X :=
      (underlyingRealTangent N (E := Fin N → ℂ) (by simp) X).2.1
    let HQ : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let HC : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
    let HQ_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
    let HC_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let H := DirectSum ℕ HQ
    let eULQ : DirectSum ℕ HQ_ulift ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
    let eULC : DirectSum ℕ HC_ulift ≃ₗ[ℂ] DirectSum ℕ HC :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
    letI : FiniteDimensional ℚ (DirectSum ℕ HQ_ulift) :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
    letI : FiniteDimensional ℚ H := Module.Finite.equiv eULQ
    let b : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm).trans
        ((smoothProjectiveTotalBettiCoefficientComparison Y).1.trans eULC)
    let e_Q : ∀ j, HQ j ≃ₗ[ℚ] Cohomology ℚ T j := fun j =>
      (cochainModelComparison ℚ T j).symm.toLinearEquiv
    let rationalIntegration : H →ₗ[ℚ] ℚ :=
      (HodgeAtoms.rationalIntegration N Y).comp (DirectSum.congrLinearEquiv e_Q).toLinearMap
    let B_Q : H → H → ℚ := fun α β => rationalIntegration (α * β)
    let hodge : ℤ → ℤ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) X).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ HC (p.toNat + q.toNat))
      else
        ⊥
    ∃ B_Q_form : LinearMap.BilinForm ℚ H,
      (∀ α β : H, B_Q_form α β = B_Q α β) ∧
      ∃ D : RationalHodgeStructure H,
        (∀ p q : ℤ, D.piece (p, q) = (hodge p q).comap b.toLinearMap) ∧
        let B_C : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] H) :=
          LinearMap.BilinForm.baseChange ℂ B_Q_form
        ∀ (z : Circle) (α β : ℂ ⊗[ℚ] H),
          B_C (D.complexWeightAction z α) (D.complexWeightAction z β) = B_C α β := by
  obtain ⟨B_Q_form, hB, D, hpieces, hRinv⟩ := real_form_invariance N Y
  refine ⟨B_Q_form, hB, D, hpieces, fun z α β => ?_⟩
  letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
  letI : FiniteDimensional ℚ (DirectSum ℕ (fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op (TopCat.of (ComplexPoint Y))))) :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
  letI : FiniteDimensional ℚ (DirectSum ℕ (fun k =>
      (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) k)) :=
    Module.Finite.equiv (DirectSum.congrLinearEquiv (fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv))
  exact complexInvarianceFromRealInvariance B_Q_form D hRinv z α β

end HodgeAtoms
