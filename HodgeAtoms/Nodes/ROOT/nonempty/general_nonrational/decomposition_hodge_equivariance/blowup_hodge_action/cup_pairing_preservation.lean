module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.trilinear_circle_invariance.cup_product_circle_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.hodge_tensor_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.rational_form_hodge_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_piece_ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.hodge_structure
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_direct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_piece_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension.api

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open TauCeti.Hodge HodgeAtoms.TwistInvariance HodgeAtoms.Offline
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The Hodge group action on the total rational Betti cohomology of a smooth connected
projective variety preserves the actual graded rational cup product and the full
cup-trace Poincaré pairing, where the trace is `rationalIntegration d Y` (rational
integration against the fundamental class, the definition of
`ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration`). -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_preservation"]
theorem blowupHodgeActionCupPairing (d : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension d Y.hom]
    [IsProjective Y.hom] [ConnectedSpace Y.left] :
    letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth d Y.hom
    letI : FiniteDimensional ℚ (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) :=
      (componentwiseBettiHodgeFacts Y).1
    let D := smoothProjectiveBettiHodgeStructure Y
    let V := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)
    let cupDeg (T : TopCat.{0}) (p q : ℕ) :
        Cohomology ℚ T p →ₗ[ℚ] Cohomology ℚ T q →ₗ[ℚ] Cohomology ℚ T (p + q) :=
      { toFun := fun a =>
          { toFun := fun b => rationalCohomologyCupOnHC T p q a b
            map_add' := fun b₁ b₂ => (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
              simp [rationalCohomologyTauCetiEquiv_cup]
            map_smul' := fun c b => (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
              simp [rationalCohomologyTauCetiEquiv_cup] }
        map_add' := fun a₁ a₂ => LinearMap.ext fun b =>
          (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
            simp [rationalCohomologyTauCetiEquiv_cup]
        map_smul' := fun c a => LinearMap.ext fun b =>
          (rationalCohomologyTauCetiEquiv T (p + q)).injective <| by
            simp [rationalCohomologyTauCetiEquiv_cup] }
    let cup : LinearMap.BilinMap ℚ V V :=
      let T := TopCat.of (ComplexPoint Y)
      DirectSum.toModule ℚ ℕ (V →ₗ[ℚ] V) fun p =>
        LinearMap.flip (DirectSum.toModule ℚ ℕ (Cohomology ℚ T p →ₗ[ℚ] V) fun q =>
          LinearMap.flip ((cupDeg T p q).compr₂
            (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ T k) (p + q))))
    let pairing : LinearMap.BilinForm ℚ V := cup.compr₂ (rationalIntegration d Y)
    ∀ (pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (Offline.hodgeGroup V D).1)),
      let a := hodgeGroupComplexPointActionHom V D pt
      (∀ x y, a ((cup.baseChange ℂ) x y) = (cup.baseChange ℂ) (a x) (a y)) ∧
      (∀ x y, (pairing.baseChange ℂ) (a x) (a y) = (pairing.baseChange ℂ) x y) := by
  intro D V cupDeg cup pairing pt a
  classical
  letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth d Y.hom
  letI : FiniteDimensional ℚ V := (componentwiseBettiHodgeFacts Y).1
  -- The invariance model: total rational Betti cohomology with lifted coefficients.
  let X : TopCat := TopCat.of (ComplexPoint Y)
  let HQ : ℕ → Type := fun k =>
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op X) : Type)
  let Hinv := DirectSum ℕ HQ
  letI : FiniteDimensional ℚ Hinv :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
  let Dinv := Classical.choose (smoothProjectiveRealization Y (by infer_instance)).2.2
  let HQ' : ℕ → Type := fun k =>
    (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)
  let eQ : Hinv ≃ₗ[ℚ] DirectSum ℕ HQ' := DirectSum.congrLinearEquiv fun k =>
    (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
  let eHC : ∀ k : ℕ, HQ' k ≃ₗ[ℚ] (Cohomology ℚ X k : Type) := fun k =>
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
      (Classical.choose (betti_hc_cochain_comparison ℚ) X)).toLinearEquiv
  let eTot : Hinv ≃ₗ[ℚ] V := eQ.trans (DirectSum.congrLinearEquiv eHC)
  let eC : (ℂ ⊗[ℚ] Hinv) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) := LinearEquiv.baseChange ℚ ℂ Hinv V eTot
  let cupQ : LinearMap.BilinMap ℚ Hinv Hinv :=
    ((LinearMap.mul ℚ _).compr₂ eQ.symm.toLinearMap).compl₁₂ eQ.toLinearMap eQ.toLinearMap
  let cupInv : LinearMap.BilinMap ℂ (ℂ ⊗[ℚ] Hinv) (ℂ ⊗[ℚ] Hinv) := cupQ.baseChange ℂ
  let cupC : LinearMap.BilinMap ℂ (ℂ ⊗[ℚ] V) (ℂ ⊗[ℚ] V) := cup.baseChange ℂ
  let pairingC : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] V) := pairing.baseChange ℂ
  let fundamentalZ := Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class d Y))
  let fundamentalQ :=
    (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X (2 * d) fundamentalZ
  let traceTop :=
    ((Module.Dual.eval ℚ (Homology ℚ X (2 * d)) fundamentalQ).comp
      (cohomologyEquivDualHomology ℚ X (2 * d)).toLinearMap).comp (eHC (2 * d)).toLinearMap
  let traceQ : Hinv →ₗ[ℚ] ℚ :=
    traceTop.comp ((DirectSum.component ℚ ℕ _ (2 * d)).comp eQ.toLinearMap)
  let BQ : LinearMap.BilinForm ℚ Hinv := cupQ.compr₂ traceQ
  let Binv : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] Hinv) := BQ.baseChange ℂ
  let ridC : (ℂ ⊗[ℚ] ℚ) →ₗ[ℚ] ℂ := (TensorProduct.rid ℚ ℂ).toLinearMap
  have hsmul : ∀ {M : Type} [AddCommGroup M] [Module ℚ M] (c : ℂ) (x : M),
      c • ((1 : ℂ) ⊗ₜ[ℚ] x) = c ⊗ₜ[ℚ] x :=
    fun c x => by
      rw [show c • ((1 : ℂ) ⊗ₜ[ℚ] x) = (c • (1 : ℂ)) ⊗ₜ[ℚ] x from rfl, smul_eq_mul,
        mul_one]
  let traceC : (ℂ ⊗[ℚ] V) →ₗ[ℚ] ℂ :=
    ridC.comp (LinearMap.restrictScalars ℚ ((rationalIntegration d Y).baseChange ℂ))
  let traceInv : (ℂ ⊗[ℚ] Hinv) →ₗ[ℚ] ℂ :=
    ridC.comp (LinearMap.restrictScalars ℚ (traceQ.baseChange ℂ))
  -- The cochain comparison to the unlifted singular model and its composite with `eC`.
  let comp : V ≃ₗ[ℚ] DirectSum ℕ HQ' :=
    DirectSum.congrLinearEquiv fun k => (cochainModelComparison ℚ X k).toLinearEquiv
  let compC : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] DirectSum ℕ HQ') :=
    LinearEquiv.baseChange ℚ ℂ V (DirectSum ℕ HQ') comp
  -- Degreewise cup formulas.
  have hcupQform : ∀ (p q : ℕ) (A : HQ p) (B : HQ q),
      cupQ (DirectSum.of HQ p A) (DirectSum.of HQ q B) =
        DirectSum.of HQ (p + q)
          ((actualComplexPointSingularCohomologyULiftIso Y ℚ (p + q)).symm.toLinearEquiv
            (X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
              (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
              (P := ModuleCat.of ℚ ℚ)
              (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
              p q (p + q) rfl
              ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).toLinearEquiv A)
              ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).toLinearEquiv B))) := by
    have heQof : ∀ (m : ℕ) (A : HQ m), eQ (DirectSum.of HQ m A) =
        DirectSum.of HQ' m ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv A) := by
      intro m A
      show (DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv)
        (DirectSum.of HQ m A) = _
      rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
      rfl
    have hULQ : ∀ (m : ℕ) (w : HQ' m),
        (actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv
          ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).symm.toLinearEquiv w) = w :=
      fun m w => (LinearEquiv.eq_symm_apply
        (actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv).mp rfl
    have hsymmQ : ∀ (m : ℕ) (w : HQ' m), eQ.symm (DirectSum.of HQ' m w) =
        DirectSum.of HQ m
          ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).symm.toLinearEquiv w) := by
      intro m w
      apply eQ.injective
      rw [LinearEquiv.apply_symm_apply, heQof, hULQ]
    have hmulQ : ∀ (p q : ℕ) (U : HQ' p) (W : HQ' q),
        DirectSum.mulHom HQ' (DirectSum.of HQ' p U) (DirectSum.of HQ' q W) =
          DirectSum.of HQ' (p + q)
            (X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
              (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
              (P := ModuleCat.of ℚ ℚ)
              (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
              p q (p + q) rfl U W) := by
      intro p q U W
      rw [DirectSum.mulHom_of_of]
      exact congrArg (DirectSum.of HQ' (p + q)) (singularCohomology_gMul_eq X ℚ U W)
    intro p q A B
    show eQ.symm (DirectSum.mulHom HQ' (eQ (DirectSum.of HQ p A))
      (eQ (DirectSum.of HQ q B))) = _
    rw [heQof, heQof, hmulQ p q
      ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).toLinearEquiv A)
      ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).toLinearEquiv B)]
    exact hsymmQ _ _
  have hcupdef : cup = DirectSum.toModule ℚ ℕ (V →ₗ[ℚ] V) fun p =>
      LinearMap.flip (DirectSum.toModule ℚ ℕ (Cohomology ℚ X p →ₗ[ℚ] V) fun q =>
        LinearMap.flip ((cupDeg X p q).compr₂
          (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ X k) (p + q)))) := rfl
  have htgtform : ∀ (p q : ℕ) (u : Cohomology ℚ X p) (v : Cohomology ℚ X q),
      cup (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ X k) p u)
          (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ X k) q v) =
        DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ X k) (p + q)
          (rationalCohomologyCupOnHC X p q u v) := by
    intro p q u v
    rw [hcupdef, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof,
      LinearMap.flip_apply, LinearMap.compr₂_apply]
    rfl
  have heHCeq : ∀ (k : ℕ) (γ : HQ' k),
      eHC k γ = (rationalCohomologyTauCetiEquiv X k).symm γ := by
    intro k γ
    exact chosenWitnessTransportDirect X k γ
  have hTauHC : ∀ (k : ℕ) (w : HQ' k),
      (rationalCohomologyTauCetiEquiv X k) (eHC k w) = w := by
    intro k w
    rw [heHCeq]
    exact LinearEquiv.apply_symm_apply _ _
  have heQof : ∀ (m : ℕ) (A : HQ m), eQ (DirectSum.of HQ m A) =
      DirectSum.of HQ' m ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv A) := by
    intro m A
    show (DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv)
      (DirectSum.of HQ m A) = _
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
    rfl
  have heTotof : ∀ (m : ℕ) (A : HQ m), eTot (DirectSum.of HQ m A) =
      DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ X k) m
        (eHC m ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv A)) := by
    intro m A
    have heHCof : ∀ (m : ℕ) (γ : HQ' m),
        (DirectSum.congrLinearEquiv eHC) (DirectSum.of HQ' m γ) =
          DirectSum.of (fun k => Cohomology ℚ X k) m (eHC m γ) := by
      intro m γ
      rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
      rfl
    show (DirectSum.congrLinearEquiv eHC) (eQ (DirectSum.of HQ m A)) = _
    rw [heQof]
    erw [heHCof]
    rfl
  have hcompOf : ∀ (m : ℕ) (γ : Cohomology ℚ X m),
      comp (DirectSum.of (fun k => Cohomology ℚ X k) m γ) =
        DirectSum.of HQ' m ((cochainModelComparison ℚ X m).toLinearEquiv γ) := by
    intro m γ
    show (DirectSum.congrLinearEquiv fun k => (cochainModelComparison ℚ X k).toLinearEquiv)
        (DirectSum.of (fun k => Cohomology ℚ X k) m γ) = _
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
    rfl
  have hcupInter : ∀ x y : Hinv, eTot (cupQ x y) = cup (eTot x) (eTot y) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => intro y; simp
    | of p A =>
      intro y
      induction y using DirectSum.induction_on with
      | zero => simp
      | of q B =>
        have hUL : (actualComplexPointSingularCohomologyULiftIso Y ℚ (p + q)).toLinearEquiv
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ (p + q)).symm.toLinearEquiv
              (X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
                (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
                (P := ModuleCat.of ℚ ℚ)
                (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
                p q (p + q) rfl
                ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).toLinearEquiv A)
                ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).toLinearEquiv B))) =
            X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
              (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
              (P := ModuleCat.of ℚ ℚ)
              (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
              p q (p + q) rfl
              ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).toLinearEquiv A)
              ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).toLinearEquiv B) :=
          (LinearEquiv.eq_symm_apply _).mp rfl
        rw [hcupQform p q A B, heTotof, heTotof, heTotof, htgtform, hUL]
        congr 1
        apply (rationalCohomologyTauCetiEquiv X (p + q)).injective
        rw [rationalCohomologyTauCetiEquiv_cup]
        erw [hTauHC (p + q), hTauHC p, hTauHC q]
      | add y₁ y₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | add x₁ x₂ ih₁ ih₂ =>
      intro y
      simp only [map_add, LinearMap.add_apply, ih₁ y, ih₂ y]
  have hcupInterC : ∀ u v : ℂ ⊗[ℚ] Hinv, cupC (eC u) (eC v) = eC (cupInv u v) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul z a =>
      intro v
      induction v using TensorProduct.inductionOn with
      | tmul w b =>
        show (cup.baseChange ℂ)
            ((LinearEquiv.baseChange ℚ ℂ Hinv V eTot) (z ⊗ₜ[ℚ] a))
            ((LinearEquiv.baseChange ℚ ℂ Hinv V eTot) (w ⊗ₜ[ℚ] b)) =
          (LinearEquiv.baseChange ℚ ℂ Hinv V eTot)
            ((cupQ.baseChange ℂ) (z ⊗ₜ[ℚ] a) (w ⊗ₜ[ℚ] b))
        simp only [LinearEquiv.baseChange_tmul, LinearMap.BilinMap.baseChange_tmul,
          hcupInter]
      | add v₁ v₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | add u₁ u₂ ih₁ ih₂ =>
      intro v
      simp only [map_add, LinearMap.add_apply, ih₁ v, ih₂ v]
  have htraceInter : ∀ x : Hinv, rationalIntegration d Y (eTot x) = traceQ x := by
    intro x
    have hint : ∀ u : V, rationalIntegration d Y u =
        Module.Dual.eval ℚ (Homology ℚ X (2 * d)) fundamentalQ
          (cohomologyEquivDualHomology ℚ X (2 * d) (u (2 * d))) := fun _ => rfl
    rw [hint]
    have hcomp : (eTot x) (2 * d) = eHC (2 * d) ((eQ x) (2 * d)) := by
      show ((DirectSum.congrLinearEquiv eHC) (eQ x)) (2 * d) = _
      rw [DirectSum.coe_congrLinearEquiv]
      rfl
    rw [hcomp]
    rfl
  have htraceInterC : ∀ u : ℂ ⊗[ℚ] Hinv, traceC (eC u) = traceInv u := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul z a =>
      show (TensorProduct.rid ℚ ℂ).toLinearMap
          (LinearMap.restrictScalars ℚ ((rationalIntegration d Y).baseChange ℂ)
            (eC (z ⊗ₜ[ℚ] a))) =
        (TensorProduct.rid ℚ ℂ).toLinearMap
          (LinearMap.restrictScalars ℚ (traceQ.baseChange ℂ) (z ⊗ₜ[ℚ] a))
      rw [LinearEquiv.baseChange_tmul]
      simp only [LinearMap.restrictScalars_apply]
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, htraceInter a]
    | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  have hpairCcup : ∀ x y : ℂ ⊗[ℚ] V, pairingC x y = traceC (cupC x y) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul z a =>
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul w b =>
        show (pairing.baseChange ℂ) (z ⊗ₜ[ℚ] a) (w ⊗ₜ[ℚ] b) =
          (TensorProduct.rid ℚ ℂ).toLinearMap
            (LinearMap.restrictScalars ℚ ((rationalIntegration d Y).baseChange ℂ)
              ((cup.baseChange ℂ) (z ⊗ₜ[ℚ] a) (w ⊗ₜ[ℚ] b)))
        rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinMap.baseChange_tmul]
        simp only [LinearMap.restrictScalars_apply]
        rw [LinearMap.baseChange_tmul]
        simp only [LinearEquiv.coe_coe, TensorProduct.rid_tmul, hsmul, mul_one]
        rw [show pairing a b = rationalIntegration d Y (cup a b) from rfl]
      | add y₁ y₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | add x₁ x₂ ih₁ ih₂ =>
      intro y
      simp only [map_add, LinearMap.add_apply, ih₁ y, ih₂ y]
  have hpairInter : ∀ u v : ℂ ⊗[ℚ] Hinv, pairingC (eC u) (eC v) = Binv u v := by
    have hB : ∀ u v : ℂ ⊗[ℚ] Hinv, Binv u v = traceInv (cupInv u v) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul z a =>
        intro v
        induction v using TensorProduct.inductionOn with
        | tmul w b =>
          show (BQ.baseChange ℂ) (z ⊗ₜ[ℚ] a) (w ⊗ₜ[ℚ] b) =
            (TensorProduct.rid ℚ ℂ).toLinearMap
              (LinearMap.restrictScalars ℚ (traceQ.baseChange ℂ)
                ((cupQ.baseChange ℂ) (z ⊗ₜ[ℚ] a) (w ⊗ₜ[ℚ] b)))
          rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinMap.baseChange_tmul]
          simp only [LinearMap.restrictScalars_apply]
          rw [LinearMap.baseChange_tmul]
          simp only [LinearEquiv.coe_coe, TensorProduct.rid_tmul, hsmul, mul_one]
          rw [show BQ a b = traceQ (cupQ a b) from rfl]
        | add v₁ v₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
      | add u₁ u₂ ih₁ ih₂ =>
        intro v
        simp only [map_add, LinearMap.add_apply, ih₁ v, ih₂ v]
    intro u v
    rw [hpairCcup, hcupInterC, htraceInterC]
    exact (hB u v).symm
  have hcanonEq : ∀ pq : ℤ × ℤ, D.piece pq = (canonicalRationalHodgeStructure Y).piece pq := by
    intro pq
    show (smoothProjectiveBettiHodgeStructure Y).piece pq =
      (canonicalRationalHodgeStructure Y).piece pq
    rw [smoothProjectiveBettiHodgeStructure_piece]
    apply le_antisymm
    · intro x hx
      have h := componentwiseBettiPiece_le_restriction Y pq Y (𝟙 Y)
        (by simp; infer_instance) (by simp; infer_instance)
        inferInstance inferInstance inferInstance hx
      rw [Submodule.mem_comap] at h
      have hid : TopCat.ofHom (Point.continuousMap (𝟙 Y)) =
          𝟙 (TopCat.of (ComplexPoint Y)) := by
        ext1; rfl
      have hl : DirectSum.lmap (fun k : ℕ =>
          cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (𝟙 Y)))) =
          LinearMap.id := by
        apply DirectSum.linearMap_ext
        intro k
        ext v
        simp [hid, cohomologyMap_id]
      rw [hl, LinearMap.baseChange_id, LinearMap.id_apply] at h
      exact h
    · intro x hx
      simp only [componentwiseBettiHodgePiece, Submodule.mem_iInf]
      intro W i _ _ hI hS hP
      letI := hI; letI := hS; letI := hP
      rw [Submodule.mem_comap]
      exact (centerPullbackHodgeMorphism i).1 pq ⟨x, hx, rfl⟩
  have hpiecesLe : ∀ pq : ℤ × ℤ, (Dinv.piece pq).map eC.toLinearMap ≤ D.piece pq := by
    have hcompE : ∀ u : ℂ ⊗[ℚ] Hinv,
        compC (eC u) = (LinearEquiv.baseChange ℚ ℂ Hinv (DirectSum ℕ HQ') eQ) u := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul z a =>
        show (LinearEquiv.baseChange ℚ ℂ V (DirectSum ℕ HQ') comp) (eC (z ⊗ₜ[ℚ] a)) =
          (LinearEquiv.baseChange ℚ ℂ Hinv (DirectSum ℕ HQ') eQ) (z ⊗ₜ[ℚ] a)
        rw [LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul,
          LinearEquiv.baseChange_tmul]
        congr 1
        induction a using DirectSum.induction_on with
        | zero => simp
        | of m A =>
          have h1 : eTot (DirectSum.of HQ m A) =
              DirectSum.of (fun k => Cohomology ℚ X k) m
                (eHC m ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv A)) :=
            heTotof m A
          rw [h1, hcompOf]
          erw [hTauHC]
          rw [heQof]
        | add a₁ a₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    intro pq x hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [hcanonEq pq]
    have hmem : compC (eC u) ∈
        ((canonicalRationalHodgeStructure Y).piece pq).map compC.toLinearMap := by
      rw [hcompE]
      have hle : ((Dinv.piece pq).map
          (LinearEquiv.baseChange ℚ ℂ Hinv (DirectSum ℕ HQ') eQ).toLinearMap) ≤
          ((canonicalRationalHodgeStructure Y).piece pq).map compC.toLinearMap := by
        obtain ⟨B'Q, hB'Q, D', hD'pieces, hCircleB'⟩ :=
          poincare_pairing_hodge_circle_invariance d Y
        have hmapEq : ((canonicalRationalHodgeStructure Y).piece pq).map
            compC.toLinearMap = D'.piece pq :=
          (canonicalRationalHodgeStructure_piece_map_eq d Y pq.1 pq.2).trans
            (hD'pieces pq.1 pq.2).symm
        rw [hmapEq, hD'pieces pq.1 pq.2]
        exact hodgePieceULiftComparison d Y pq
      exact hle ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hww⟩ := hmem
    have hweq : w = eC u := compC.injective hww
    rw [hweq] at hw
    exact hw
  have hdec : ∀ z : Circle,
      eC.toLinearMap.comp (Dinv.complexWeightAction z).toLinearMap =
        (D.complexWeightAction z).toLinearMap.comp eC.toLinearMap :=
    fun z => dec_hodge_quotient_equivariance Dinv D eC.toLinearMap hpiecesLe z
  have hcupCircleInv : ∀ (s : Circle) x y,
      Dinv.complexWeightAction s (cupInv x y) =
        cupInv (Dinv.complexWeightAction s x) (Dinv.complexWeightAction s y) := by
    intro s x y
    exact cupProductCircleEquivariance d Y s x y
  have hpairCircleInv : ∀ (s : Circle) x y,
      Binv (Dinv.complexWeightAction s x) (Dinv.complexWeightAction s y) = Binv x y := by
    intro s x y
    exact (cup_pairing_invariance d Y).2.2.2.2.2.2.1 s x y
  have hdecx : ∀ (z : Circle) (w : ℂ ⊗[ℚ] Hinv),
      eC (Dinv.complexWeightAction z w) = D.complexWeightAction z (eC w) :=
    fun z w => LinearMap.congr_fun (hdec z) w
  have hcircleCup : ∀ (z : Circle) x y,
      D.complexWeightAction z (cupC x y) =
        cupC (D.complexWeightAction z x) (D.complexWeightAction z y) := by
    intro z x y
    have step1 : cupC x y = eC (cupInv (eC.symm x) (eC.symm y)) := by
      rw [← hcupInterC (eC.symm x) (eC.symm y)]
      simp only [LinearEquiv.apply_symm_apply]
    rw [step1, ← hdecx, hcupCircleInv, ← hcupInterC, hdecx, hdecx]
    simp only [LinearEquiv.apply_symm_apply]
  have hcirclePair : ∀ (z : Circle) x y,
      pairingC (D.complexWeightAction z x) (D.complexWeightAction z y) = pairingC x y := by
    intro z x y
    have key : ∀ u v : ℂ ⊗[ℚ] Hinv,
        pairingC (D.complexWeightAction z (eC u)) (D.complexWeightAction z (eC v)) =
          pairingC (eC u) (eC v) := by
      intro u v
      rw [← hdecx z u, ← hdecx z v, hpairInter, hpairCircleInv, hpairInter]
    have h := key (eC.symm x) (eC.symm y)
    simpa only [LinearEquiv.apply_symm_apply] using h
  -- The transported circle action appearing in the tensor equivariance theorems.
  let cancel := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ V
  let cT : Circle → (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) := fun z =>
    cancel.symm.trans
      ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] V) (ℝ ⊗[ℚ] V)
        (CircleAction.circle_action D z)).trans cancel)
  have hcEq : ∀ (z : Circle) (w : ℂ ⊗[ℚ] V), cT z w = D.complexWeightAction z w := by
    intro z w
    have hx := (CircleAction.circle_action_complexification D).2 z (cancel.symm w)
    change D.complexWeightAction z (cancel (cancel.symm w)) = _ at hx
    rw [LinearEquiv.apply_symm_apply] at hx
    show cancel (((CircleAction.circle_action D z).toLinearMap.baseChange ℂ)
        (cancel.symm w)) = D.complexWeightAction z w
    exact hx.symm
  -- Multilinear packaging of the cup product and the pairing.
  let asMultilinear {R M N : Type} [CommSemiring R] [AddCommMonoid M] [Module R M]
      [AddCommMonoid N] [Module R N] (b : LinearMap.BilinMap R M N) :
      MultilinearMap (RingHom.id R) (fun _ : Fin 2 => M) N :=
    LinearMap.uncurryLeft (M := fun _ : Fin 2 => M)
      ((MultilinearMap.ofSubsingletonₗ R (RingHom.id R) M N (0 : Fin 1)).toLinearMap.comp b)
  let Fcup : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 => V) V := asMultilinear cup
  let Fpair : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 => V) ℚ := asMultilinear pairing
  have hFCcup : ∀ v : Fin 2 → ℂ ⊗[ℚ] V,
      (∑ k, formStabilizerScalarExtension
          (((Module.finBasis ℚ V).coord k).compMultilinearMap Fcup) ℂ v •
        ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ V) k)) = cupC (v 0) (v 1) := by
    intro v
    have hbundled : (∑ k, (formStabilizerScalarExtension
        (((Module.finBasis ℚ V).coord k).compMultilinearMap Fcup) ℂ).smulRight
          (1 ⊗ₜ[ℚ] (Module.finBasis ℚ V) k)) = asMultilinear cupC := by
      apply Module.Basis.ext_multilinear
        (fun _ => Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ V))
      intro a
      simp only [Algebra.TensorProduct.basis_apply, MultilinearMap.sum_apply,
        MultilinearMap.smulRight_apply, formStabilizerScalarExtension_one_tmul,
        LinearMap.compMultilinearMap_apply]
      show (∑ k, algebraMap ℚ ℂ ((Module.finBasis ℚ V).coord k
          (cup ((Module.finBasis ℚ V) (a 0)) ((Module.finBasis ℚ V) (a 1)))) •
        ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ V) k)) =
        (cup.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ V) (a 0))
          ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ V) (a 1))
      rw [LinearMap.BilinMap.baseChange_tmul]
      simp only [one_mul, one_smul]
      have hw : ∀ k, algebraMap ℚ ℂ ((Module.finBasis ℚ V).coord k
            (cup ((Module.finBasis ℚ V) (a 0)) ((Module.finBasis ℚ V) (a 1)))) •
          ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ V) k) =
          (1 : ℂ) ⊗ₜ[ℚ] (((Module.finBasis ℚ V).coord k
            (cup ((Module.finBasis ℚ V) (a 0)) ((Module.finBasis ℚ V) (a 1)))) •
            (Module.finBasis ℚ V) k) := by
        intro k
        rw [hsmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      simp only [hw]
      simp only [← TensorProduct.tmul_sum, Module.Basis.coord_apply,
        Module.Basis.sum_repr]
    calc (∑ k, formStabilizerScalarExtension
          (((Module.finBasis ℚ V).coord k).compMultilinearMap Fcup) ℂ v •
        ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ V) k))
        = (∑ k, (formStabilizerScalarExtension
            (((Module.finBasis ℚ V).coord k).compMultilinearMap Fcup) ℂ).smulRight
            (1 ⊗ₜ[ℚ] (Module.finBasis ℚ V) k)) v := by simp
      _ = asMultilinear cupC v := by rw [hbundled]
      _ = cupC (v 0) (v 1) := rfl
  have hFCpair : ∀ v : Fin 2 → ℂ ⊗[ℚ] V,
      formStabilizerScalarExtension Fpair ℂ v = pairingC (v 0) (v 1) := by
    intro v
    have hbundled : formStabilizerScalarExtension Fpair ℂ = asMultilinear pairingC := by
      apply Module.Basis.ext_multilinear
        (fun _ => Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ V))
      intro a
      simp only [Algebra.TensorProduct.basis_apply]
      rw [formStabilizerScalarExtension_one_tmul]
      show algebraMap ℚ ℂ (pairing ((Module.finBasis ℚ V) (a 0))
          ((Module.finBasis ℚ V) (a 1))) =
        (pairing.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ V) (a 0))
          ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ V) (a 1))
      rw [LinearMap.BilinForm.baseChange_tmul]
      simp only [mul_one, Algebra.algebraMap_eq_smul_one]
    have hv := congrArg (fun F : MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin 2 => ℂ ⊗[ℚ] V) ℂ => F v) hbundled
    exact hv
  have hCircleC : ∀ (z : Circle) (v : Fin 2 → ℂ ⊗[ℚ] V),
      (∑ k, formStabilizerScalarExtension
          (((Module.finBasis ℚ V).coord k).compMultilinearMap Fcup) ℂ
          (fun i => cT z (v i)) •
        ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ V) k)) =
        cT z (∑ k, formStabilizerScalarExtension
          (((Module.finBasis ℚ V).coord k).compMultilinearMap Fcup) ℂ v •
        ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ V) k)) := by
    intro z v
    rw [hFCcup, hFCcup, hcEq, hcEq, hcEq]
    exact (hcircleCup z (v 0) (v 1)).symm
  have hCircleP : ∀ (z : Circle) (v : Fin 2 → ℂ ⊗[ℚ] V),
      formStabilizerScalarExtension Fpair ℂ (fun i => cT z (v i)) =
        formStabilizerScalarExtension Fpair ℂ v := by
    intro z v
    rw [hFCpair, hFCpair, hcEq, hcEq]
    exact hcirclePair z (v 0) (v 1)
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · have h := hodgeTensorEquivariance V D 2 Fcup hCircleC pt ![x, y]
    simp only [hFCcup] at h
    simpa using h.symm
  · have h := rationalFormHodgeInvariant V D 2 Fpair hCircleP pt ![x, y]
    simp only [hFCpair] at h
    simpa using h

end HodgeAtoms
