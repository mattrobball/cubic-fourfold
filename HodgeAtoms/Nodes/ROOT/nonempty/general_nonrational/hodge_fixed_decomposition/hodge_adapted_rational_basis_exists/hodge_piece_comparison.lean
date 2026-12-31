module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.hodge_structureChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth projective complex variety `Y`, a total rational Betti cohomology class `w` has
`1 ⊗ w` in the sum of the diagonal Hodge pieces `⨆ p, H^{p,p}` of
`smoothProjectiveBettiHodgeStructure Y.over` if and only if its complexification in lifted Tau Ceti
singular cohomology belongs to `(hodgeClassSpaces Y).1.1`. -/
theorem rationalBetti_mem_diagonalHodge_iff
    (Y : SmoothProjectiveComplexVariety)
    (w : DirectSum ℕ (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let liftQ : DirectSum ℕ (fun n => Singular.Cohomology ℚ T n) ≃ₗ[ℚ]
        DirectSum ℕ (fun n =>
          (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
            (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)) :=
      DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℚ T n).toLinearEquiv.trans
          (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).toLinearEquiv.symm
    ((1 : ℂ) ⊗ₜ[ℚ] w ∈
      ⨆ p : ℤ, (TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over).piece (p, p)) ↔
    (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
      ((1 : ℂ) ⊗ₜ[ℚ] liftQ w) ∈ (hodgeClassSpaces Y).1.1 := by
  classical
  dsimp only
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let N := TopologicalSpace.dim Y.scheme
  have : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
  have : AlgebraicGeometry.IsIntegral Y.over.left := Y.isIntegral
  have : Smooth Y.over.hom := Y.smooth
  have : IsProjective Y.over.hom := Y.projective
  have : CompactSpace (ComplexPoint Y.over) := inferInstance
  have : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint Y.over) :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin N → ℂ) ∞ (ComplexPoint Y.over))
  let HQ_plain : ℕ → Type := fun k =>
    T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
  let HC_plain : ℕ → Type := fun k =>
    T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
  let HQ_ulift : ℕ → Type := fun k =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
  let HC_ulift : ℕ → Type := fun k =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
  let DR : ℕ → Type 1 := fun k => DeRhamHypercohomology Y.over (k : ℤ)
  let H₀ := DirectSum ℕ (fun k => Singular.Cohomology ℚ T k)
  let H_plain := DirectSum ℕ HQ_plain
  let eULQ : DirectSum ℕ HQ_ulift ≃ₗ[ℚ] H_plain :=
    DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv
  let eULC : DirectSum ℕ HC_ulift ≃ₗ[ℂ] DirectSum ℕ HC_plain :=
    DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv
  let b : (ℂ ⊗[ℚ] H_plain) ≃ₗ[ℂ] DirectSum ℕ HC_plain :=
    (LinearEquiv.baseChange ℚ ℂ H_plain (DirectSum ℕ HQ_ulift) eULQ.symm).trans
      ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1.trans eULC)
  let e_Q : ∀ j, HQ_plain j ≃ₗ[ℚ] Singular.Cohomology ℚ T j := fun j =>
    (cochainModelComparison ℚ T j).symm.toLinearEquiv
  let e : H_plain ≃ₗ[ℚ] H₀ := DirectSum.congrLinearEquiv e_Q
  let φ : (ℂ ⊗[ℚ] H₀) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H_plain) :=
    LinearEquiv.baseChange ℚ ℂ H₀ H_plain e.symm
  let c : DirectSum ℕ HC_plain ≃ₗ[ℂ] DirectSum ℕ DR :=
    DirectSum.congrLinearEquiv fun n => singularToDeRhamComparison Y.over n
  let TDR := TwistInvariance.totalBettiToDeRham Y.over
  let liftQ : H₀ ≃ₗ[ℚ] DirectSum ℕ HQ_ulift :=
    DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℚ T n).toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).toLinearEquiv.symm
  let F_ulift : (ℂ ⊗[ℚ] H₀) ≃ₗ[ℂ] DirectSum ℕ HC_ulift :=
    (LinearEquiv.baseChange ℚ ℂ H₀ (DirectSum ℕ HQ_ulift) liftQ).trans
      (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
  have hliftQ_eq : liftQ = e.symm.trans eULQ.symm := by
    apply LinearEquiv.toLinearMap_injective
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro x
    change DirectSum.lmap (fun k => ((cochainModelComparison ℚ T k).toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv.symm).toLinearMap)
        (DirectSum.lof ℚ ℕ _ n x) =
      DirectSum.lmap (fun k => (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv.symm.toLinearMap)
        (DirectSum.lmap (fun k => (e_Q k).symm.toLinearMap) (DirectSum.lof ℚ ℕ _ n x))
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof]
    exact (DirectSum.lmap_lof (R := ℚ) (fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv.symm.toLinearMap) n
      ((e_Q n).symm x)).symm
  have hF_plain : φ.trans b = F_ulift.trans eULC := by
    apply LinearEquiv.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
    | tmul z x =>
      change b (φ (z ⊗ₜ[ℚ] x)) = eULC (F_ulift (z ⊗ₜ[ℚ] x))
      simp only [b, φ, F_ulift, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
      rw [hliftQ_eq]
      rfl
  have hTDR_eq : TDR = c.toLinearMap.comp (eULC.toLinearMap.comp F_ulift.toLinearMap) := by
    have hComp : TDR.comp φ.symm.toLinearMap = c.toLinearMap.comp b.toLinearMap :=
      hodgeStructure_comparison_compatibility Y.over
    have h1 := congrArg (fun f : (ℂ ⊗[ℚ] H_plain) →ₗ[ℂ] DirectSum ℕ DR =>
      f.comp φ.toLinearMap) hComp
    have hleft : (TDR.comp φ.symm.toLinearMap).comp φ.toLinearMap = TDR := by
      ext z x
      simp
    rw [hleft] at h1
    rw [h1]
    have hright : (c.toLinearMap.comp b.toLinearMap).comp φ.toLinearMap =
        c.toLinearMap.comp (φ.trans b).toLinearMap := rfl
    rw [hright, hF_plain]
    rfl
  have hIsoEq_C : ∀ n : ℕ,
      actualComplexPointSingularCohomologyULiftIso Y.over ℂ n =
        (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ T).1 := by
    intro n
    apply Iso.ext
    unfold actualComplexPointSingularCohomologyULiftIso singularCochainULiftIso
    dsimp only [Functor.mapIso_hom]
    congr 1
  let hodgeUL (p : ℕ) : Submodule ℂ (DirectSum ℕ HC_ulift) :=
    (hodgeComponentULift (E := Fin N → ℂ) (ComplexPoint Y.over) p p).map
      (DirectSum.lof ℂ ℕ HC_ulift (p + p))
  have hpiece_eq : ∀ p : ℤ,
      (TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over).piece (p, p) =
        (if 0 ≤ p then hodgeUL p.toNat else ⊥).comap F_ulift.toLinearMap := by
    intro p
    change TwistInvariance.componentwiseBettiHodgePiece Y.over (p, p) = _
    rw [TwistInvariance.componentwiseBettiIntegral Y.over (p, p)]
    have hcan : (_root_.canonicalRationalHodgeStructure Y.over).piece (p, p) =
        (if 0 ≤ p then
          (hodgePiece Y.over p p ((p + p).toNat : ℤ)).map
            (DirectSum.lof ℂ ℕ DR (p + p).toNat)
        else ⊥).comap TDR := by
      by_cases hp : 0 ≤ p
      · have hp2 : 0 ≤ p ∧ 0 ≤ p := ⟨hp, hp⟩
        simp only [hp, ↓reduceIte]
        exact ite_eq_left_iff.mpr fun h => (h hp2).elim
      · have hp2 : ¬ (0 ≤ p ∧ 0 ≤ p) := fun h => hp h.1
        simp only [hp, ↓reduceIte, Submodule.comap_bot]
        exact (ite_eq_right_iff.mpr fun h => (hp2 h).elim).trans
          (LinearMap.ker_eq_bot.mpr (TwistInvariance.totalBettiToDeRham_bijective Y.over).1).symm
    rw [hcan, hTDR_eq, ← LinearMap.comp_assoc, Submodule.comap_comp]
    congr 1
    by_cases hp : 0 ≤ p
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
      have htoNat : ((m : ℤ) + (m : ℤ)).toNat = m + m := by
        rw [← Nat.cast_add, Int.toNat_natCast]
      rw [htoNat]
      have hΦ := singularToDeRhamComparison_hodgePiece N Y.over m m
      have hUL_map : (hodgeComponentULift (E := Fin N → ℂ) (ComplexPoint Y.over) m m).map
          (actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + m)).toLinearEquiv.toLinearMap =
          (deRhamClass (E := Fin N → ℂ) (ComplexPoint Y.over)).2 m m := by
        let fIso := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (m + m)).mapIso
          (singularCochainULiftIso ℂ T).1
        have hfEq : (actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + m)).toLinearEquiv.toLinearMap =
            fIso.hom.hom := by
          rw [hIsoEq_C (m + m)]
          rfl
        rw [hfEq]
        unfold hodgeComponentULift
        have hcomp_id : fIso.hom.hom.comp fIso.inv.hom = LinearMap.id := by
          ext z
          exact ConcreteCategory.congr_hom fIso.inv_hom_id z
        exact (Submodule.map_comp fIso.inv.hom fIso.hom.hom _).symm.trans
          (by rw [hcomp_id]; exact Submodule.map_id _)
      have hce_lof : (c.toLinearMap.comp eULC.toLinearMap).comp
          (DirectSum.lof ℂ ℕ HC_ulift (m + m)) =
          (DirectSum.lof ℂ ℕ DR (m + m)).comp
            ((singularToDeRhamComparison Y.over (m + m)).toLinearMap.comp
              (actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + m)).toLinearEquiv.toLinearMap) := by
        apply LinearMap.ext
        intro z
        change DirectSum.lmap (fun k => (singularToDeRhamComparison Y.over k).toLinearMap)
          (DirectSum.lmap (fun k => (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.toLinearMap)
            (DirectSum.lof ℂ ℕ HC_ulift (m + m) z)) = _
        rw [DirectSum.lmap_lof]
        exact DirectSum.lmap_lof (R := ℂ)
          (fun k => (singularToDeRhamComparison Y.over k).toLinearMap) (m + m) _
      have hmap_eq : (hodgeUL m).map (c.toLinearMap.comp eULC.toLinearMap) =
          (hodgePiece Y.over (m : ℤ) (m : ℤ) ((m + m : ℕ) : ℤ)).map
            (DirectSum.lof ℂ ℕ DR (m + m)) :=
        calc (hodgeUL m).map (c.toLinearMap.comp eULC.toLinearMap)
            = (hodgeComponentULift (E := Fin N → ℂ) (ComplexPoint Y.over) m m).map
                ((c.toLinearMap.comp eULC.toLinearMap).comp (DirectSum.lof ℂ ℕ HC_ulift (m + m))) :=
              (Submodule.map_comp _ _ _).symm
          _ = (hodgeComponentULift (E := Fin N → ℂ) (ComplexPoint Y.over) m m).map
                ((DirectSum.lof ℂ ℕ DR (m + m)).comp
                  ((singularToDeRhamComparison Y.over (m + m)).toLinearMap.comp
                    (actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + m)).toLinearEquiv.toLinearMap)) := by
              rw [hce_lof]
          _ = (((hodgeComponentULift (E := Fin N → ℂ) (ComplexPoint Y.over) m m).map
                (actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + m)).toLinearEquiv.toLinearMap).map
                (singularToDeRhamComparison Y.over (m + m)).toLinearMap).map
                (DirectSum.lof ℂ ℕ DR (m + m)) :=
              (Submodule.map_comp _ _ _).trans (congrArg (Submodule.map _) (Submodule.map_comp _ _ _))
          _ = (hodgePiece Y.over (m : ℤ) (m : ℤ) ((m + m : ℕ) : ℤ)).map
                (DirectSum.lof ℂ ℕ DR (m + m)) := by
              rw [hUL_map, hΦ]
      rw [← hmap_eq]
      have hinj : Function.Injective (c.toLinearMap.comp eULC.toLinearMap) := (eULC.trans c).injective
      exact Submodule.comap_map_eq_of_injective hinj (hodgeUL m)
    · simp only [hp, ↓reduceIte, Submodule.comap_bot]
      have hinj : Function.Injective (c.toLinearMap.comp eULC.toLinearMap) := (eULC.trans c).injective
      exact LinearMap.ker_eq_bot.mpr hinj
  have hiSup_comap : (⨆ p : ℤ, (TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over).piece (p, p)) =
      (⨆ p : ℕ, hodgeUL p).comap F_ulift.toLinearMap := by
    have h1 : (⨆ p : ℤ, (TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over).piece (p, p)) =
        ⨆ p : ℤ, (if 0 ≤ p then hodgeUL p.toNat else ⊥).comap F_ulift.toLinearMap := by
      congr 1
      funext p
      exact hpiece_eq p
    rw [h1]
    have h2 : (⨆ p : ℤ, (if 0 ≤ p then hodgeUL p.toNat else ⊥).comap F_ulift.toLinearMap) =
        (⨆ p : ℤ, if 0 ≤ p then hodgeUL p.toNat else ⊥).comap F_ulift.toLinearMap := by
      let o := Submodule.orderIsoMapComap F_ulift.symm
      have ho : ∀ S : Submodule ℂ (DirectSum ℕ HC_ulift), o S = S.comap F_ulift.toLinearMap :=
        fun S => Submodule.map_equiv_eq_comap_symm F_ulift.symm S
      simp only [← ho]
      exact (o.map_iSup _).symm
    rw [h2]
    congr 1
    apply le_antisymm
    · refine iSup_le fun p => ?_
      by_cases hp : 0 ≤ p
      · simp only [hp, ↓reduceIte]
        exact le_iSup hodgeUL p.toNat
      · simp only [hp, ↓reduceIte, bot_le]
    · refine iSup_le fun m => ?_
      have hm : (if 0 ≤ (m : ℤ) then hodgeUL (m : ℤ).toNat else ⊥) = hodgeUL m := by
        simp
      rw [← hm]
      exact le_iSup (fun p : ℤ => if 0 ≤ p then hodgeUL p.toNat else ⊥) (m : ℤ)
  rw [hiSup_comap, Submodule.mem_comap]
  have hF_apply : F_ulift.toLinearMap ((1 : ℂ) ⊗ₜ[ℚ] w) =
      (smoothProjectiveTotalBettiCoefficientComparison Y.over).1 ((1 : ℂ) ⊗ₜ[ℚ] liftQ w) := by
    simp [F_ulift, LinearEquiv.baseChange_tmul]
  rw [hF_apply]
  -- Now compare `⨆ p : ℕ, hodgeUL p` with `(hodgeClassSpaces Y).1.1` on the rational element `liftQ w`.
  let _ : ∀ n, Module ℚ (HC_ulift n) := fun n => Module.compHom (HC_ulift n) (algebraMap ℚ ℂ)
  let _ : ∀ n, IsScalarTower ℚ ℂ (HC_ulift n) := fun n =>
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let jMap : ∀ n, HQ_ulift n →ₗ[ℚ] HC_ulift n := fun n => (complexCoefficients (ComplexPoint Y.over) n).1.1
  let diagonal : ∀ p : ℕ, Submodule ℂ (HC_ulift (2 * p)) := fun p =>
    (two_mul p).symm ▸ hodgeComponentULift (E := Fin N → ℂ) (ComplexPoint Y.over) p p
  have hHdg_eq : ∀ p : ℕ,
      HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p) =
        ((diagonal p).restrictScalars ℚ).comap (jMap (2 * p)) := fun p =>
    pureHodgeClass_eq_inverseImage p (jMap (2 * p)) (diagonal p)
      (pureHodgeStructureDegree Y p)
      (pureHodgeStructureDegree_piece Y p)
  have hhodgeUL_eq : ∀ p : ℕ,
      hodgeUL p = (diagonal p).map (DirectSum.lof ℂ ℕ HC_ulift (2 * p)) := by
    intro p
    have haux : ∀ (m : ℕ) (hm : p + p = m),
        (hm ▸ hodgeComponentULift (E := Fin N → ℂ) (ComplexPoint Y.over) p p).map
          (DirectSum.lof ℂ ℕ HC_ulift m) = hodgeUL p := by
      rintro _ rfl
      rfl
    exact (haux (2 * p) (two_mul p).symm).symm
  set y : DirectSum ℕ HC_ulift :=
    (smoothProjectiveTotalBettiCoefficientComparison Y.over).1 ((1 : ℂ) ⊗ₜ[ℚ] liftQ w)
  have hy_eq : y = DirectSum.lmap jMap (liftQ w) := by
    have hspec := (smoothProjectiveTotalBettiCoefficientComparison Y.over).2 (1 : ℂ) (liftQ w)
    simpa [y, jMap] using hspec
  have hA_eq := (hodgeClassSpaces Y).2.1
  constructor
  · intro hy
    rw [← DirectSum.sum_support_of y]
    refine Submodule.sum_mem _ fun n _ => ?_
    change DirectSum.lof ℂ ℕ HC_ulift n (y n) ∈ (hodgeClassSpaces Y).1.1
    by_cases heven : Even n
    · obtain ⟨p, rfl⟩ := heven
      have h2p : p + p = 2 * p := (two_mul p).symm
      rw [h2p]
      have hcomp_mem : y (2 * p) ∈ diagonal p := by
        have hle : (⨆ q : ℕ, hodgeUL q).map (DirectSum.component ℂ ℕ HC_ulift (2 * p)) ≤
            diagonal p := by
          rw [Submodule.map_iSup]
          refine iSup_le fun q => ?_
          rw [hhodgeUL_eq q, ← Submodule.map_comp]
          by_cases hqp : q = p
          · subst hqp
            rintro _ ⟨z, hz, rfl⟩
            simpa using hz
          · have hne : 2 * q ≠ 2 * p := by omega
            rintro _ ⟨z, _, rfl⟩
            change (DirectSum.of HC_ulift (2 * q) z) (2 * p) ∈ diagonal p
            rw [DirectSum.of_eq_of_ne (2 * q) (2 * p) z (Ne.symm hne)]
            exact Submodule.zero_mem _
        exact hle (Submodule.mem_map_of_mem hy)
      have hy_val : y (2 * p) = jMap (2 * p) ((liftQ w) (2 * p)) := by
        rw [hy_eq]
        rfl
      have hx_hdg : (liftQ w) (2 * p) ∈
          HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p) := by
        rw [hHdg_eq p, Submodule.mem_comap]
        exact hy_val ▸ hcomp_mem
      rw [hA_eq]
      refine le_iSup (fun q : ℕ =>
        (Submodule.span ℂ (Set.range fun x :
          HodgeStructure.Pure.hodgeClasses q (pureHodgeStructureDegree Y q) =>
            jMap (2 * q) x)).map (DirectSum.lof ℂ ℕ HC_ulift (2 * q))) p ?_
      refine Submodule.mem_map_of_mem ?_
      rw [hy_val]
      exact Submodule.subset_span ⟨⟨(liftQ w) (2 * p), hx_hdg⟩, rfl⟩
    · have hyn : y n = 0 := by
        have hle : (⨆ q : ℕ, hodgeUL q).map (DirectSum.component ℂ ℕ HC_ulift n) ≤ ⊥ := by
          rw [Submodule.map_iSup]
          refine iSup_le fun q => ?_
          rw [hhodgeUL_eq q, ← Submodule.map_comp]
          have hne : 2 * q ≠ n := fun h => heven ⟨q, by omega⟩
          rintro _ ⟨z, _, rfl⟩
          change (DirectSum.of HC_ulift (2 * q) z) n = 0
          exact DirectSum.of_eq_of_ne (2 * q) n z (Ne.symm hne)
        exact hle (Submodule.mem_map_of_mem hy)
      rw [hyn, map_zero]
      exact Submodule.zero_mem _
  · intro hy
    rw [hA_eq] at hy
    have hle : (⨆ p : ℕ,
        (Submodule.span ℂ (Set.range fun x :
          HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p) =>
            jMap (2 * p) x)).map (DirectSum.lof ℂ ℕ HC_ulift (2 * p))) ≤
        ⨆ p : ℕ, hodgeUL p := by
      refine iSup_le fun p => ?_
      refine le_trans ?_ (le_iSup hodgeUL p)
      rw [hhodgeUL_eq p]
      refine Submodule.map_mono ?_
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      rw [hHdg_eq p] at hx
      exact hx
    exact hle hy

end HodgeAtoms
