module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.fixed_classes

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The restricted quantum Euler operator maps `A_Y ⊗_ℂ Ĉ_Y` and `V_Y ⊗_ℂ Ĉ_Y` into themselves. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance"]
theorem scalarFirstEulerOperator_invariant
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :
    (∀ x ∈ (transportedHodgeSpaces Y).1.baseChange (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)),
      scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e x ∈
        (transportedHodgeSpaces Y).1.baseChange (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A))) ∧
    (∀ x ∈ (transportedHodgeSpaces Y).2.baseChange (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)),
      scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e x ∈
        (transportedHodgeSpaces Y).2.baseChange (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A))) := by
  classical
  let k₀ : (i : Fin (s + 1)) → m < i.val → ℕ := fun i hi => Classical.choose (hdeg i hi)
  have hk : ∀ i : {i : Fin (s + 1) // m < i.val}, 2 ≤ k₀ i.1 i.2 ∧ deg i.1 = 2 * k₀ i.1 i.2 :=
    fun ⟨i, hi⟩ => Classical.choose_spec (hdeg i hi)
  have heuler := eulerRestrictions Y A hA s m hms φ deg hφ hunit hdeg2 (fun ⟨i, hi⟩ => k₀ i hi) hk L e
  obtain ⟨h1, h2, -⟩ := heuler
  refine ⟨?_, ?_⟩
  · intro x hx
    unfold scalarFirstEulerOperator
    simp only [LinearEquiv.conj_apply_apply]
    generalize hflip : (AddEquiv.linearEquiv
      (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A))
      (TensorProduct.comm ℂ
        (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A))
        (⨁ (n : ℕ), Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)).symm.toAddEquiv) = flip
    have hflip_tmul : ∀ (a : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (f : TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A)),
        flip (a ⊗ₜ[ℂ] f) = f ⊗ₜ[ℂ] a := by
      intro a f
      rw [← hflip]
      rfl
    have hflip_symm_tmul : ∀ (f : TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A))
        (a : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)),
        flip.symm (f ⊗ₜ[ℂ] a) = a ⊗ₜ[ℂ] f := by
      intro f a
      rw [← hflip]
      rfl
    let toX : (⨁ r : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op (TopCat.of (ComplexPoint Y.over))))) ≃ₗ[ℂ]
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
      DirectSum.congrLinearEquiv (fun r =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans
          ((Iso.refl _).trans
            ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ)
                (TopCat.of (ComplexPoint Y.over))))).toLinearEquiv)
    have hto : ∀ a, toX a = complexPointULiftToBetti Y.over a :=
      fun a => ulift_total_comparison_eq Y a
    have h1' : ∀ t ∈ LinearMap.range (LinearMap.rTensor
      (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A))
      (Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.1).subtype),
      (restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2
        (fun i hi => ⟨k₀ i hi, (hk ⟨i, hi⟩).1, (hk ⟨i, hi⟩).2⟩) L e) t ∈
        LinearMap.range (LinearMap.rTensor
          (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A))
          (Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.1).subtype) := h1
    have htrans_to_euler : ∀ a, a ∈ (hodgeClassSpaces Y).1.1 →
        complexPointULiftToBetti Y.over a ∈ Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.1 := by
      intro a ha
      exact ⟨a, ha, hto a⟩
    have heuler_to_trans : ∀ a, a ∈ (hodgeClassSpaces Y).1.1 →
        toX a ∈ (transportedHodgeSpaces Y).1 := by
      intro a ha
      exact ⟨a, ha, (hto a).symm⟩
    have h_symm : ∀ y ∈ (transportedHodgeSpaces Y).1.baseChange
        (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A)),
        flip.symm y ∈ LinearMap.range (LinearMap.rTensor
          (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A))
          (Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.1).subtype) := by
      intro y hy
      obtain ⟨w, rfl⟩ := hy
      induction w using TensorProduct.inductionOn with
      | tmul a u =>
        have h1w : ((transportedHodgeSpaces Y).1.subtype.baseChange
          (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A))) (a ⊗ₜ u) =
            a ⊗ₜ (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) := by
          simp
        rw [h1w, hflip_symm_tmul]
        obtain ⟨b, hb, hbu⟩ := u.2
        have hmEuler : (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) ∈
            Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.1 := by
          rw [← hbu]
          exact ⟨b, hb, hto b⟩
        refine ⟨⟨(u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)),
            hmEuler⟩ ⊗ₜ[ℂ] a, ?_⟩
        simp [LinearMap.rTensor_tmul]
      | add w₁ w₂ ih₁ ih₂ =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ ih₁ ih₂
    have h_flip : ∀ t ∈ LinearMap.range (LinearMap.rTensor
        (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A))
        (Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.1).subtype),
        flip t ∈ (transportedHodgeSpaces Y).1.baseChange
          (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A)) := by
      intro t ht
      obtain ⟨w, rfl⟩ := ht
      induction w using TensorProduct.inductionOn with
      | tmul u a =>
        have hrt : (LinearMap.rTensor
          (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A))
          (Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.1).subtype) (u ⊗ₜ a) =
            (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) ⊗ₜ a := by
          simp
        rw [hrt, hflip_tmul]
        obtain ⟨b, hb, hbu⟩ := u.2
        have hu_trans : (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) ∈
            (transportedHodgeSpaces Y).1 := by
          rw [← hbu]
          exact heuler_to_trans b hb
        exact Submodule.tmul_mem_baseChange_of_mem a hu_trans
      | add w₁ w₂ ih₁ ih₂ =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ ih₁ ih₂
    have h1mem := h_symm x hx
    have h2mem := h1' _ h1mem
    exact h_flip _ h2mem
  · intro x hx
    unfold scalarFirstEulerOperator
    simp only [LinearEquiv.conj_apply_apply]
    generalize hflip : (AddEquiv.linearEquiv
      (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A))
      (TensorProduct.comm ℂ
        (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A))
        (⨁ (n : ℕ), Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)).symm.toAddEquiv) = flip
    have hflip_tmul : ∀ (a : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (f : TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A)),
        flip (a ⊗ₜ[ℂ] f) = f ⊗ₜ[ℂ] a := by
      intro a f
      rw [← hflip]
      rfl
    have hflip_symm_tmul : ∀ (f : TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A))
        (a : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)),
        flip.symm (f ⊗ₜ[ℂ] a) = a ⊗ₜ[ℂ] f := by
      intro f a
      rw [← hflip]
      rfl
    let toX : (⨁ r : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op (TopCat.of (ComplexPoint Y.over))))) ≃ₗ[ℂ]
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
      DirectSum.congrLinearEquiv (fun r =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans
          ((Iso.refl _).trans
            ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ)
                (TopCat.of (ComplexPoint Y.over))))).toLinearEquiv)
    have hto : ∀ a, toX a = complexPointULiftToBetti Y.over a :=
      fun a => ulift_total_comparison_eq Y a
    have h2' : ∀ t ∈ LinearMap.range (LinearMap.rTensor
      (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A))
      (Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.2).subtype),
      (restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2
        (fun i hi => ⟨k₀ i hi, (hk ⟨i, hi⟩).1, (hk ⟨i, hi⟩).2⟩) L e) t ∈
        LinearMap.range (LinearMap.rTensor
          (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A))
          (Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.2).subtype) := h2
    have htrans_to_euler : ∀ a, a ∈ (hodgeClassSpaces Y).1.2 →
        complexPointULiftToBetti Y.over a ∈ Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.2 := by
      intro a ha
      exact ⟨a, ha, hto a⟩
    have heuler_to_trans : ∀ a, a ∈ (hodgeClassSpaces Y).1.2 →
        toX a ∈ (transportedHodgeSpaces Y).2 := by
      intro a ha
      exact ⟨a, ha, (hto a).symm⟩
    have h_symm : ∀ y ∈ (transportedHodgeSpaces Y).2.baseChange
        (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A)),
        flip.symm y ∈ LinearMap.range (LinearMap.rTensor
          (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A))
          (Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.2).subtype) := by
      intro y hy
      obtain ⟨w, rfl⟩ := hy
      induction w using TensorProduct.inductionOn with
      | tmul a u =>
        have h1w : ((transportedHodgeSpaces Y).2.subtype.baseChange
          (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A))) (a ⊗ₜ u) =
            a ⊗ₜ (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) := by
          simp
        rw [h1w, hflip_symm_tmul]
        obtain ⟨b, hb, hbu⟩ := u.2
        have hmEuler : (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) ∈
            Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.2 := by
          rw [← hbu]
          exact ⟨b, hb, hto b⟩
        refine ⟨⟨(u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)),
            hmEuler⟩ ⊗ₜ[ℂ] a, ?_⟩
        simp [LinearMap.rTensor_tmul]
      | add w₁ w₂ ih₁ ih₂ =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ ih₁ ih₂
    have h_flip : ∀ t ∈ LinearMap.range (LinearMap.rTensor
        (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A))
        (Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.2).subtype),
        flip t ∈ (transportedHodgeSpaces Y).2.baseChange
          (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A)) := by
      intro t ht
      obtain ⟨w, rfl⟩ := ht
      induction w using TensorProduct.inductionOn with
      | tmul u a =>
        have hrt : (LinearMap.rTensor
          (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A))
          (Submodule.map toX.toLinearMap (hodgeClassSpaces Y).1.2).subtype) (u ⊗ₜ a) =
            (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) ⊗ₜ a := by
          simp
        rw [hrt, hflip_tmul]
        obtain ⟨b, hb, hbu⟩ := u.2
        have hu_trans : (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) ∈
            (transportedHodgeSpaces Y).2 := by
          rw [← hbu]
          exact heuler_to_trans b hb
        exact Submodule.tmul_mem_baseChange_of_mem a hu_trans
      | add w₁ w₂ ih₁ ih₂ =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ ih₁ ih₂
    have h1mem := h_symm x hx
    have h3mem := h2' _ h1mem
    exact h_flip _ h3mem

end HodgeAtoms
