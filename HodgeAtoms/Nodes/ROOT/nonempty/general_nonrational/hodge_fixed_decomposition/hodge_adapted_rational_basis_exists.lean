module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.api.adapted_basis_intro
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.extend_homogeneous_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.hodge_piece_comparison
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import Mathlib.GroupTheory.GroupAction.Embedding

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Any homogeneous rational Hodge basis `φ` of `(hodgeClassSpaces Y).1.1` (with `φ 0` the unit)
extends to a homogeneous rational Betti basis `φQ` of `⨁ n, H^n(Y; ℚ)` with `φQ 0 = 1`, adapted to
the rational Hodge classes along the initial segment `0 .. s` (`IsHodgeAdaptedBasis`), such that
the complexified basis `(quantumPoincareBasis Y φQ).1` agrees on `0 .. s` with the transported
basis vectors of `φ`. -/
@[blueprint "hodge_adapted_rational_basis_exists"]
theorem exists_hodgeAdaptedRationalBasis_extending
    (Y : SmoothProjectiveComplexVariety) [ConnectedSpace Y.scheme]
    (s : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint)))) :
    ∃ (L : ℕ) (hsL : s ≤ L)
      (φQ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
      (eQ : Fin (L + 1) → ℕ)
      (_ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a)
      (_ : φQ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Y.over)))),
      let emb : Fin (s + 1) ↪ Fin (L + 1) := Fin.castLEEmb (Nat.add_le_add_right hsL 1)
      let S : Finset (Fin (L + 1)) := Finset.univ.map emb
      IsHodgeAdaptedBasis Y φQ S ∧
      (∀ j : Fin (s + 1), eQ (emb j) = deg j) ∧
      ∀ j : Fin (s + 1),
        (quantumPoincareBasis Y φQ).1 (emb j) = complexPointULiftToBetti Y.over (φ j).val := by
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let H := DirectSum ℕ (fun n => Singular.Cohomology ℚ T n)
  let HQ : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
  let HC : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
  let _ : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  let _ : ∀ n, IsScalarTower ℚ ℂ (HC n) := fun n =>
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let compareQ (n : ℕ) :
      ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) ≃ₗ[ℚ]
        Singular.Cohomology ℚ T n :=
    (cochainModelComparison ℚ T n).symm.toLinearEquiv
  have hcompareQ_eq : ∀ n : ℕ, compareQ n =
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv := by
    intro n
    have hc : Classical.choose (betti_hc_cochain_comparison ℚ) T = bettiHcCochainIso ℚ T := by
      apply Iso.ext
      ext j f
      exact (Classical.choose_spec (betti_hc_cochain_comparison ℚ)).1 T j f
    rw [hc]
    rfl
  let liftQ : H ≃ₗ[ℚ] DirectSum ℕ HQ := DirectSum.congrLinearEquiv fun n =>
    (compareQ n).symm.trans (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).toLinearEquiv.symm
  let coeffChange : (ℂ ⊗[ℚ] DirectSum ℕ HQ) ≃ₗ[ℂ] DirectSum ℕ HC :=
    (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
  let toC : H →ₗ[ℚ] DirectSum ℕ HC :=
    (coeffChange.toLinearMap.restrictScalars ℚ).comp
      ((TensorProduct.mk ℚ ℂ (DirectSum ℕ HQ) (1 : ℂ)).comp liftQ.toLinearMap)
  have hqpb : ∀ {J : Type} [Fintype J] [DecidableEq J] (b : Module.Basis J ℚ H) (i : J),
      (quantumPoincareBasis Y b).1 i = complexPointULiftToBetti Y.over (toC (b i)) := by
    intro J _ _ b i
    let compareQ_ch (n : ℕ) :
        ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) ≃ₗ[ℚ]
          Singular.Cohomology ℚ T n :=
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv
    let compareC_ch (n : ℕ) :
        ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) ≃ₗ[ℂ]
          Singular.Cohomology ℂ T n :=
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
    let liftQ_ch : H ≃ₗ[ℚ] DirectSum ℕ HQ := DirectSum.congrLinearEquiv fun n =>
      (compareQ_ch n).symm.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).toLinearEquiv.symm
    let unliftC_ch : DirectSum ℕ HC ≃ₗ[ℂ] DirectSum ℕ (fun n => Singular.Cohomology ℂ T n) :=
      DirectSum.congrLinearEquiv fun n =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ n).toLinearEquiv.trans (compareC_ch n)
    have hlift_eq : liftQ_ch = liftQ :=
      congrArg DirectSum.congrLinearEquiv (funext fun n =>
        congrArg
          (fun e => e.symm.trans (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).toLinearEquiv.symm)
          (hcompareQ_eq n).symm)
    have hunlift_eq : unliftC_ch = complexPointULiftToBetti Y.over :=
      congrArg DirectSum.congrLinearEquiv (funext fun n =>
        congrArg
          (fun e => (actualComplexPointSingularCohomologyULiftIso Y.over ℂ n).toLinearEquiv.trans e)
          (complexBettiCompare_eq_choose T n).symm)
    have hqpb_def : (quantumPoincareBasis Y b).1 =
        (((b.map liftQ_ch).baseChange ℂ).map coeffChange).map unliftC_ch := rfl
    rw [hqpb_def, hlift_eq, hunlift_eq]
    simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    rfl
  have htoC_liftQ_symm_of : ∀ (n : ℕ) (a : HQ n),
      toC (liftQ.symm (DirectSum.of HQ n a)) =
        DirectSum.of HC n ((complexCoefficients (ComplexPoint Y.over) n).1.1 a) := by
    intro n a
    change coeffChange ((1 : ℂ) ⊗ₜ[ℚ] liftQ (liftQ.symm (DirectSum.of HQ n a))) = _
    rw [LinearEquiv.apply_symm_apply]
    have hspec := (smoothProjectiveTotalBettiCoefficientComparison Y.over).2 (1 : ℂ)
      (DirectSum.of HQ n a)
    have hlmap : DirectSum.lmap (fun m => (complexCoefficients (ComplexPoint Y.over) m).1.1)
        (DirectSum.of HQ n a) =
        DirectSum.of HC n ((complexCoefficients (ComplexPoint Y.over) n).1.1 a) :=
      DirectSum.lmap_lof (R := ℚ) (fun m => (complexCoefficients (ComplexPoint Y.over) m).1.1) n a
    simpa [coeffChange, hlmap] using hspec
  have hv_data : ∀ j : Fin (s + 1), ∃ (a : HQ (deg j)),
      toC (liftQ.symm (DirectSum.of HQ (deg j) a)) = (φ j).val := by
    intro j
    obtain ⟨p, a, hdeg, hφj⟩ := hφ j
    rw [hdeg]
    exact ⟨a.val, (htoC_liftQ_symm_of (2 * p) a.val).trans hφj.symm⟩
  let aQ : ∀ j : Fin (s + 1), HQ (deg j) := fun j => (hv_data j).choose
  let v : Fin (s + 1) → H := fun j => liftQ.symm (DirectSum.of HQ (deg j) (aQ j))
  have hv_toC : ∀ j : Fin (s + 1), toC (v j) = (φ j).val := fun j => (hv_data j).choose_spec
  have hv_homog : ∀ j : Fin (s + 1), ∃ a, v j = DirectSum.of _ (deg j) a := by
    intro j
    let aH : Singular.Cohomology ℚ T (deg j) :=
      compareQ (deg j) ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg j)).toLinearEquiv (aQ j))
    refine ⟨aH, ?_⟩
    apply liftQ.injective
    rw [LinearEquiv.apply_symm_apply]
    have hstep : liftQ (DirectSum.of (fun n => Singular.Cohomology ℚ T n) (deg j) aH) =
        DirectSum.of HQ (deg j)
          (((compareQ (deg j)).symm.trans
            (actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg j)).toLinearEquiv.symm) aH) :=
      DirectSum.lmap_lof (R := ℚ) (fun n => ((compareQ n).symm.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).toLinearEquiv.symm).toLinearMap)
        (deg j) aH
    rw [hstep]
    congr 1
    change aQ j =
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg j)).toLinearEquiv.symm
        ((compareQ (deg j)).symm
          (compareQ (deg j)
            ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg j)).toLinearEquiv (aQ j))))
    have h1 : (compareQ (deg j)).symm
        (compareQ (deg j)
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg j)).toLinearEquiv (aQ j))) =
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg j)).toLinearEquiv (aQ j) :=
      (compareQ (deg j)).symm_apply_apply _
    exact ((LinearEquiv.symm_apply_apply
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg j)).toLinearEquiv (aQ j)).symm).trans
      (congrArg (actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg j)).toLinearEquiv.symm
        h1.symm)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have hπ1 : π 1 = 1 := by
    have := LinearMap.congr_fun hπ (1 : ℚ)
    simpa using this
  have htoC_inj : Function.Injective toC := by
    intro x1 x2 h12
    have ht : (1 : ℂ) ⊗ₜ[ℚ] liftQ x1 = (1 : ℂ) ⊗ₜ[ℚ] liftQ x2 := coeffChange.injective h12
    let projQ : ℂ ⊗[ℚ] DirectSum ℕ HQ →ₗ[ℚ] DirectSum ℕ HQ :=
      (TensorProduct.lid ℚ (DirectSum ℕ HQ)).toLinearMap.comp (LinearMap.rTensor (DirectSum ℕ HQ) π)
    have hq : liftQ x1 = liftQ x2 := by
      have := congrArg projQ ht
      simpa [projQ, hπ1] using this
    exact liftQ.injective hq
  have hv_zero : v 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ T) := by
    apply htoC_inj
    rw [hv_toC 0, hunit]
    let d := TopologicalSpace.dim Y.scheme
    have : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    have : IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) (⊤ : WithTop ℕ∞) Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) (⊤ : WithTop ℕ∞)
          Y.analyticPoint)
    let unitQ : HQ 0 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℚ T).1).inv.hom) (TopCat.singularCohomologyZeroOne (k := ℚ) T)
    have hIsoEq_Q : actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0 =
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℚ T).1 := by
      apply Iso.ext
      unfold actualComplexPointSingularCohomologyULiftIso singularCochainULiftIso
      dsimp only [Functor.mapIso_hom]
      congr 1
    have hlift_unit : liftQ.symm (DirectSum.of HQ 0 unitQ) =
        DirectSum.of (fun n => Singular.Cohomology ℚ T n) 0 (Singular.cohomologyUnitZero ℚ T) := by
      apply liftQ.injective
      rw [LinearEquiv.apply_symm_apply]
      have hstep : liftQ (DirectSum.of (fun n => Singular.Cohomology ℚ T n) 0
          (Singular.cohomologyUnitZero ℚ T)) =
          DirectSum.of HQ 0
            (((compareQ 0).symm.trans
              (actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).toLinearEquiv.symm)
              (Singular.cohomologyUnitZero ℚ T)) :=
        DirectSum.lmap_lof (R := ℚ) (fun n => ((compareQ n).symm.trans
          (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).toLinearEquiv.symm).toLinearMap)
          0 (Singular.cohomologyUnitZero ℚ T)
      rw [hstep]
      congr 1
      rw [← cochainModelComparison_symm_singularCohomologyZeroOne ℚ T]
      change unitQ = (actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).toLinearEquiv.symm
        ((compareQ 0).symm (compareQ 0 (TopCat.singularCohomologyZeroOne (k := ℚ) T)))
      rw [LinearEquiv.symm_apply_apply, hIsoEq_Q]
      rfl
    rw [← hlift_unit, htoC_liftQ_symm_of]
    congr 1
    exact (singularHodgeUnitULift (E := Fin d → ℂ) Y.analyticPoint).1.symm
  have hv_li : LinearIndependent ℚ v := by
    have hφ_li_C : LinearIndependent ℂ (fun j => (φ j).val) :=
      φ.linearIndependent.map' (hodgeClassSpaces Y).1.1.subtype (Submodule.ker_subtype _)
    have hφ_li_Q : LinearIndependent ℚ (fun j => (φ j).val) :=
      hφ_li_C.restrict_scalars' ℚ
    have hcomp : toC ∘ v = fun j => (φ j).val := funext hv_toC
    exact LinearIndependent.of_comp toC (hcomp ▸ hφ_li_Q)
  have hHdg_span : ∀ w : H,
      ((1 : ℂ) ⊗ₜ[ℚ] w ∈
        ⨆ p : ℤ, (TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over).piece (p, p)) ↔
      w ∈ Submodule.span ℚ (Set.range v) := by
    intro w
    have hiff : ((1 : ℂ) ⊗ₜ[ℚ] w ∈
        ⨆ p : ℤ, (TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over).piece (p, p)) ↔
        toC w ∈ (hodgeClassSpaces Y).1.1 :=
      rationalBetti_mem_diagonalHodge_iff Y w
    rw [hiff]
    constructor
    · intro hw
      let c : Fin (s + 1) → ℂ := fun j => φ.repr ⟨toC w, hw⟩ j
      have hsum : toC w = ∑ j : Fin (s + 1), c j • (φ j).val := by
        have h1 := congrArg (hodgeClassSpaces Y).1.1.subtype (φ.sum_repr ⟨toC w, hw⟩).symm
        simp only [map_sum, LinearMap.map_smul, Submodule.coe_subtype] at h1
        exact h1
      have htensor_HQ : (1 : ℂ) ⊗ₜ[ℚ] liftQ w = ∑ j : Fin (s + 1), c j ⊗ₜ[ℚ] liftQ (v j) := by
        apply coeffChange.injective
        rw [map_sum]
        calc coeffChange ((1 : ℂ) ⊗ₜ[ℚ] liftQ w)
            = toC w := rfl
          _ = ∑ j : Fin (s + 1), c j • (φ j).val := hsum
          _ = ∑ j : Fin (s + 1), c j • coeffChange ((1 : ℂ) ⊗ₜ[ℚ] liftQ (v j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← hv_toC j]
              rfl
          _ = ∑ j : Fin (s + 1), coeffChange (c j ⊗ₜ[ℚ] liftQ (v j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have htensor : (1 : ℂ) ⊗ₜ[ℚ] w = ∑ j : Fin (s + 1), c j ⊗ₜ[ℚ] v j := by
        have h1 := congrArg (LinearMap.lTensor ℂ liftQ.symm.toLinearMap) htensor_HQ
        simpa [map_sum] using h1
      let proj : ℂ ⊗[ℚ] H →ₗ[ℚ] H :=
        (TensorProduct.lid ℚ H).toLinearMap.comp (LinearMap.rTensor H π)
      have hw_eq : w = ∑ j : Fin (s + 1), π (c j) • v j := by
        have h1 := congrArg proj htensor
        simpa [proj, hπ1, map_sum] using h1
      rw [hw_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, rfl⟩
        rw [hv_toC j]
        exact (φ j).property
      · simp
      · intro x y _ _ hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      · intro q x _ hx
        rw [map_smul]
        exact Submodule.smul_mem _ (algebraMap ℚ ℂ q) hx
  have : FiniteDimensional ℚ H :=
    (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  obtain ⟨L, hsL, φQ, eQ, hφQ_homog, hφQ_emb, heQ_emb⟩ :=
    exists_homogeneousBasis_extending (K := ℚ) s v deg hv_homog hv_li
  let emb : Fin (s + 1) ↪ Fin (L + 1) := Fin.castLEEmb (Nat.add_le_add_right hsL 1)
  have hφQ_unit : φQ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ T) := by
    have h0 : emb 0 = 0 := by ext; simp [emb]
    rw [← h0, hφQ_emb 0, hv_zero]
  refine ⟨L, hsL, φQ, eQ, hφQ_homog, hφQ_unit, ?_, heQ_emb, ?_⟩
  · have hS_img : φQ '' (Finset.univ.map emb : Set (Fin (L + 1))) = Set.range v := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and,
        Set.mem_range]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, (hφQ_emb j).symm⟩
      · rintro ⟨j, rfl⟩
        exact ⟨emb j, ⟨j, rfl⟩, hφQ_emb j⟩
    refine isHodgeAdaptedBasis_intro Y φQ (Finset.univ.map emb) (fun i => ?_) (fun w hw => ?_)
    · rw [hHdg_span (φQ i), ← hS_img]
      constructor
      · intro hi
        exact Submodule.subset_span ⟨i, hi, rfl⟩
      · intro hmem
        by_contra hi
        have hcoord0 : ∀ x ∈ Submodule.span ℚ (φQ '' (Finset.univ.map emb : Set (Fin (L + 1)))),
            φQ.repr x i = 0 := by
          intro x hx
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨i', hi', rfl⟩
            have hne : i' ≠ i := fun heq => hi (heq ▸ hi')
            rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne)]
          · simp
          · intro a b _ _ ha hb; simp [ha, hb]
          · intro q a _ ha; simp [ha]
        have h1 := hcoord0 (φQ i) hmem
        simp [Module.Basis.repr_self] at h1
    · rw [hS_img]
      exact (hHdg_span w).mp hw
  · intro j
    rw [hqpb φQ (emb j), hφQ_emb j, hv_toC j]

end HodgeAtoms
