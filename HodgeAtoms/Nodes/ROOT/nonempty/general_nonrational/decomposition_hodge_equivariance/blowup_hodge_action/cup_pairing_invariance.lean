module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.cup_product_equivariance_from_invariant_forms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.cup_trace_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_direct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.trilinear_circle_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.baseChangeCircleInvarianceOfPieceMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_piece_ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Algebra
open AlgebraicTopology.Singular
open scoped BigOperators CategoryTheory MonObj TensorProduct

namespace HodgeAtoms

set_option Elab.async false in
/-- The geometric Hodge action on total Betti cohomology preserves the cup-trace forms
and the cup product. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance"]
theorem cup_pairing_invariance
    (n : ℕ) (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension n Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left] :
    letI : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
    let X := TopCat.of (ComplexPoint Y)
    let HQ : ℕ → Type := fun k =>
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op X) : Type)
    let H := DirectSum ℕ HQ
    letI : FiniteDimensional ℚ H :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
    let D := Classical.choose (smoothProjectiveRealization Y (by infer_instance)).2.2
    let G := Subobject.underlying.obj (Offline.hodgeGroup H D).1
    let ρ := hodgeGroupComplexPointActionHom H D
    let P := (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ))
    let V := ℂ ⊗[ℚ] H
    let HQ' : ℕ → Type := fun k =>
      (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)
    let eQ : H ≃ₗ[ℚ] DirectSum ℕ HQ' := DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
    let eHC : ∀ k : ℕ, X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) k ≃ₗ[ℚ] Cohomology ℚ X k := fun k =>
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) X)).toLinearEquiv
    let fundamentalZ := Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class n Y))
    let fundamentalQ :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X (2 * n) fundamentalZ
    let traceTop :=
      ((Module.Dual.eval ℚ (Homology ℚ X (2 * n)) fundamentalQ).comp
        (cohomologyEquivDualHomology ℚ X (2 * n)).toLinearMap).comp (eHC (2 * n)).toLinearMap
    let traceQ : H →ₗ[ℚ] ℚ :=
      traceTop.comp ((DirectSum.component ℚ ℕ _ (2 * n)).comp eQ.toLinearMap)
    let cupQ : LinearMap.BilinMap ℚ H H :=
      ((LinearMap.mul ℚ _).compr₂ eQ.symm.toLinearMap).compl₁₂ eQ.toLinearMap eQ.toLinearMap
    let BQ : LinearMap.BilinForm ℚ H := cupQ.compr₂ traceQ
    let cup : V →ₗ[ℂ] V →ₗ[ℂ] V := LinearMap.BilinMap.baseChange ℂ cupQ
    let B : LinearMap.BilinForm ℂ V := LinearMap.BilinForm.baseChange ℂ BQ
    let TQ : H → H → H → ℚ := fun x y z => BQ (cupQ x y) z
    let T : V → V → V → ℂ := fun x y z => B (cup x y) z
    let eC := (smoothProjectiveTotalBettiCoefficientComparison Y).1.trans
      (DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv.trans
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv))
    let BC := Classical.choose (poincare_pairing n Y)
    (∀ x y, B x y = BC (eC x) (eC y)) ∧
    (∀ x y z : H, T (1 ⊗ₜ[ℚ] x) (1 ⊗ₜ[ℚ] y) (1 ⊗ₜ[ℚ] z) = algebraMap ℚ ℂ (TQ x y z)) ∧
    (∀ x, (∀ y, B x y = 0) → x = 0) ∧
    (∀ y, (∀ x, B x y = 0) → y = 0) ∧
    (∀ (i j : ℕ) (x : Cohomology ℂ X i) (y : Cohomology ℂ X j), i + j ≠ 2 * n →
      B (eC.symm (DirectSum.of (fun k => Cohomology ℂ X k) i x))
        (eC.symm (DirectSum.of (fun k => Cohomology ℂ X k) j y)) = 0) ∧
    (∀ (cup' : V →ₗ[ℂ] V →ₗ[ℂ] V), (∀ x y z, B (cup' x y) z = T x y z) → cup' = cup) ∧
    (∀ (s : Circle) x y, B (D.complexWeightAction s x) (D.complexWeightAction s y) = B x y) ∧
    (∀ (s : Circle) x y z,
      T (D.complexWeightAction s x) (D.complexWeightAction s y)
        (D.complexWeightAction s z) = T x y z) ∧
    (∀ g x y, B (ρ g x) (ρ g y) = B x y) ∧
    (∀ g x y z, T (ρ g x) (ρ g y) (ρ g z) = T x y z) ∧
    (∀ g x y, ρ g (cup x y) = cup (ρ g x) (ρ g y)) ∧
    (∀ (K : Grp (Over (Spec (CommRingCat.of ℚ)))) (f : K ⟶ G)
        (p : P ⟶ (Grp.forget _).obj K),
      let A := ρ (p ≫ (Grp.forget _).map f)
      (∀ x y, B (A x) (A y) = B x y) ∧
      (∀ x y z, T (A x) (A y) (A z) = T x y z) ∧
      (∀ x y, A (cup x y) = cup (A x) (A y))) := by
  intro X HQ H D G ρ P V HQ' eQ eHC fundamentalZ fundamentalQ traceTop traceQ cupQ BQ cup B TQ T eC BC
  let _ : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
  have hComparison (x y : V) : B x y = BC (eC x) (eC y) :=
    cup_trace_coefficient_comparison n Y x y
  have hDescent (x y z : H) :
      T (1 ⊗ₜ[ℚ] x) (1 ⊗ₜ[ℚ] y) (1 ⊗ₜ[ℚ] z) = algebraMap ℚ ℂ (TQ x y z) := by
    change LinearMap.BilinForm.baseChange ℂ BQ
      (LinearMap.BilinMap.baseChange ℂ cupQ (1 ⊗ₜ[ℚ] x) (1 ⊗ₜ[ℚ] y))
      (1 ⊗ₜ[ℚ] z) = algebraMap ℚ ℂ (BQ (cupQ x y) z)
    rw [LinearMap.BilinMap.baseChange_tmul, one_mul, LinearMap.BilinForm.baseChange_tmul,
      one_mul, ← Algebra.algebraMap_eq_smul_one]
  have hDual := (Classical.choose_spec (poincare_pairing n Y)).2.2.2.2
  have hLeft (x : V) (hx : ∀ y, B x y = 0) : x = 0 := by
    apply eC.injective
    rw [map_zero]
    apply hDual.1
    intro y
    simpa only [hComparison, LinearEquiv.apply_symm_apply] using hx (eC.symm y)
  have hRight (y : V) (hy : ∀ x, B x y = 0) : y = 0 := by
    apply eC.injective
    rw [map_zero]
    apply hDual.2.1
    intro x
    simpa only [hComparison, LinearEquiv.apply_symm_apply] using hy (eC.symm x)
  have hDegrees (i j : ℕ) (x : Cohomology ℂ X i) (y : Cohomology ℂ X j)
      (hij : i + j ≠ 2 * n) :
      B (eC.symm (DirectSum.of (fun k => Cohomology ℂ X k) i x))
        (eC.symm (DirectSum.of (fun k => Cohomology ℂ X k) j y)) = 0 := by
    rw [hComparison, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (Classical.choose_spec (poincare_pairing n Y)).2.2.1 i j x y hij
  have hCircleB (s : Circle) (x y : V) :
      B (D.complexWeightAction s x) (D.complexWeightAction s y) = B x y := by
    obtain ⟨B'Q, hB'Q, D', hD'pieces, hCircleB'⟩ :=
      poincare_pairing_hodge_circle_invariance n Y
    let _ : FiniteDimensional ℚ H :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
    let _ : FiniteDimensional ℚ (DirectSum ℕ HQ') := Module.Finite.equiv eQ
    refine baseChangeCircleInvarianceOfPieceMap eQ D D' BQ B'Q ?_ ?_ s (hCircleB' s) x y
    · intro v w
      rw [hB'Q]
      have hint : ∀ u,
          HodgeAtoms.rationalIntegration n Y u
          = (cohomologyEquivDualHomology ℚ X (2 * n) (u (2 * n)))
            (((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X (2 * n))
              (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class n Y)))) :=
        fun _ => rfl
      simp only [BQ, cupQ, traceQ, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, traceTop,
        eHC, Module.Dual.eval_apply]
      rw [hint]
      have hcompEk : ∀ y : DirectSum ℕ HQ',
          ((DirectSum.congrLinearEquiv fun k =>
            (cochainModelComparison ℚ X k).symm.toLinearEquiv) y) (2 * n)
          = (cochainModelComparison ℚ X (2 * n)).symm.toLinearEquiv (y (2 * n)) := by
        intro y
        simp only [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply, LinearEquiv.coe_coe]
      rw [hcompEk, chosenWitnessTransportDirect X (2 * n)]
      rfl
    · intro pq
      rw [hD'pieces pq.1 pq.2]
      exact hodgePieceULiftComparison n Y pq
  have hCircleT (s : Circle) (x y z : V) :
      T (D.complexWeightAction s x) (D.complexWeightAction s y)
        (D.complexWeightAction s z) = T x y z :=
    trilinear_circle_invariance n Y s x y z
  let Y' : SmoothProjectiveComplexVariety :=
    { scheme := Y.left, structureMap := Y.hom, smooth := inferInstance,
      projective := inferInstance }
  let _ : FiniteDimensional ℚ H :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
  let asMultilinear {R M N : Type} [CommSemiring R]
      [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
      (b : LinearMap.BilinMap R M N) :
      MultilinearMap (RingHom.id R) (fun _ : Fin 2 => M) N :=
    LinearMap.uncurryLeft (M := fun _ : Fin 2 => M)
      ((MultilinearMap.ofSubsingletonₗ R (RingHom.id R) M N (0 : Fin 1)).toLinearMap.comp b)
  have transfer (k : ℕ) (hk : 1 ≤ k)
      (FQ : MultilinearMap (RingHom.id ℚ) (fun _ : Fin k => H) ℚ)
      (FC : MultilinearMap (RingHom.id ℂ) (fun _ : Fin k => V) ℂ)
      (hCast : ∀ v : Fin k → H, FC (fun i => 1 ⊗ₜ[ℚ] v i) = algebraMap ℚ ℂ (FQ v))
      (hCircle : ∀ (s : Circle) (v : Fin k → V),
        FC (fun i => D.complexWeightAction s (v i)) = FC v) :
      ∀ g (v : Fin k → V), FC (fun i => ρ g (v i)) = FC v := by
    classical
    let b := Module.finBasis ℚ H
    let bC := Algebra.TensorProduct.basis ℂ b
    have hext : formStabilizerScalarExtension FQ ℂ = FC := by
      apply Module.Basis.ext_multilinear (fun _ => bC)
      intro v
      have hcoord (a j : Fin (Module.finrank ℚ H)) :
          (Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ H)).coord a (bC j) =
            if a = j then 1 else 0 := by
        change bC.coord a (bC j) = _
        simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
      have hv : FC (fun i => bC (v i)) = algebraMap ℚ ℂ (FQ (fun i => b (v i))) := by
        rw [show (fun i => bC (v i)) = (fun i => 1 ⊗ₜ[ℚ] b (v i)) from
          funext (fun i => Algebra.TensorProduct.basis_apply b (v i))]
        exact hCast (fun i => b (v i))
      rw [hv]
      simp only [formStabilizerScalarExtension, FunLike.coe_sum, Finset.sum_apply,
        MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply, hcoord,
        Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff]
      simp [b]
    have h := hodgeInvariantRationalForm Y' D k hk FQ
    simp only [hext] at h
    apply h
    intro s v
    let c := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H
    have hAct (x : V) :
        D.complexWeightAction s x =
          c (((CircleAction.circle_action D s).toLinearMap.baseChange ℂ) (c.symm x)) := by
      have hx := (CircleAction.circle_action_complexification D).2 s (c.symm x)
      change D.complexWeightAction s (c (c.symm x)) = _ at hx
      rwa [c.apply_symm_apply] at hx
    change FC (fun i =>
      c (((CircleAction.circle_action D s).toLinearMap.baseChange ℂ) (c.symm (v i)))) = FC v
    simpa only [← hAct] using hCircle s v
  have hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y := by
    intro g x y
    have h := transfer 2 (by decide) (asMultilinear BQ) (asMultilinear B) ?_ ?_ g ![x, y]
    · exact h
    · intro v
      change B (1 ⊗ₜ[ℚ] v 0) (1 ⊗ₜ[ℚ] v 1) = algebraMap ℚ ℂ (BQ (v 0) (v 1))
      change LinearMap.BilinForm.baseChange ℂ BQ
        (1 ⊗ₜ[ℚ] v 0) (1 ⊗ₜ[ℚ] v 1) = _
      rw [LinearMap.BilinForm.baseChange_tmul, one_mul, ← Algebra.algebraMap_eq_smul_one]
    · exact fun s v => hCircleB s (v 0) (v 1)
  have hT : ∀ g x y z, T (ρ g x) (ρ g y) (ρ g z) = T x y z := by
    intro g x y z
    let FQ : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 3 => H) ℚ :=
      MultilinearMap.uncurryRight (M := fun _ : Fin 3 => H) (asMultilinear (cupQ.compr₂ BQ))
    let FC : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => V) ℂ :=
      MultilinearMap.uncurryRight (M := fun _ : Fin 3 => V) (asMultilinear (cup.compr₂ B))
    exact transfer 3 (by decide) FQ FC
      (fun v => hDescent (v 0) (v 1) (v 2))
      (fun s v => hCircleT s (v 0) (v 1) (v 2)) g ![x, y, z]
  have hCup : ∀ g x y, ρ g (cup x y) = cup (ρ g x) (ρ g y) := by
    exact cup_product_equivariance_from_invariant_forms Y' D cup B T (fun _ _ _ => rfl) hLeft hB hT
  refine ⟨hComparison, hDescent, hLeft, hRight, hDegrees, ?_, hCircleB, hCircleT, hB, hT, hCup, ?_⟩
  · intro cup' h
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    apply sub_eq_zero.mp
    apply hLeft
    intro z
    rw [map_sub, LinearMap.sub_apply, h]
    exact sub_self _
  · intro K f p
    exact ⟨hB _, hT _, hCup _⟩

end HodgeAtoms

end
