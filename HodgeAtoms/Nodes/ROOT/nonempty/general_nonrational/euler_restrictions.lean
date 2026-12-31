module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficientwise_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.commuting_preservation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.circle_action_of_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.euler_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.child3
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.fixed_classes
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped ContDiff DirectSum Manifold TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The restricted quantum Euler operator `κ_Y` maps `A_Y ⊗ Ĉ_Y` and `V_Y ⊗ Ĉ_Y` into themselves.
Each coefficient of `Q^β x^I` in `κ_Y` maps `A_Y` into `A_Y` and maps `H^{p,q}` into
`⊕_s H^{p+s,q+s}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions"]
theorem eulerRestrictions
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
    (k : {i : Fin (s + 1) // m < i.val} → ℕ)
    (hk : ∀ i, 2 ≤ k i ∧ deg i.1 = 2 * k i)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ T n
    let V : Type := Option {i : Fin (s + 1) // m < i.val}
    let M := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let Chat : Type := TauCeti.NovikovSeries (MvPowerSeries V ℂ) M
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let HC' : ℕ → Type := fun r =>
      ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
    let compareC (r : ℕ) :
        ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) ≃ₗ[ℂ]
          Singular.Cohomology ℂ T r :=
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
    let uliftC (r : ℕ) : HC' r ≃ₗ[ℂ] Singular.Cohomology ℂ T r :=
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans
        (compareC r)
    let toX : (⨁ r : ℕ, HC' r) ≃ₗ[ℂ] X := DirectSum.congrLinearEquiv (fun r => uliftC r)
    let d := TopologicalSpace.dim Y.scheme
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    let piece : ℕ → ℕ → Submodule ℂ X := fun p q =>
      ((hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p q).map
        (DirectSum.lof ℂ ℕ (fun r => HC' r) (p + q))).map toX.toLinearMap
    letI : Module Chat (X ⊗[ℂ] Chat) :=
      (TensorProduct.comm ℂ Chat X).symm.toAddEquiv.module Chat
    let κ : X ⊗[ℂ] Chat →ₗ[Chat] X ⊗[ℂ] Chat :=
      restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2
        (fun i hi => ⟨k ⟨i, hi⟩, (hk ⟨i, hi⟩).1, (hk ⟨i, hi⟩).2⟩) L e
    let coefficient (β : M) (I : V →₀ ℕ) : Chat →ₗ[ℂ] ℂ :=
      { toFun := fun f => MvPowerSeries.coeff I (f.coeff β)
        map_add' := fun a b =>
          (congrArg (MvPowerSeries.coeff I) (TauCeti.NovikovSeries.coeff_add a b β)).trans
            (map_add (MvPowerSeries.coeff I) _ _)
        map_smul' := fun c a =>
          (congrArg (MvPowerSeries.coeff I) (TauCeti.NovikovSeries.coeff_smul c a β)).trans
            (map_smul (MvPowerSeries.coeff I) c _) }
    let C (β : M) (I : V →₀ ℕ) : X → X := fun v =>
      TensorProduct.rid ℂ X
        (TensorProduct.map LinearMap.id (coefficient β I) (κ (v ⊗ₜ[ℂ] (1 : Chat))))
    let AX : Submodule ℂ X := (hodgeClassSpaces Y).1.1.map toX.toLinearMap
    let VX : Submodule ℂ X := (hodgeClassSpaces Y).1.2.map toX.toLinearMap
    (∀ t ∈ LinearMap.range (LinearMap.rTensor Chat AX.subtype),
      κ t ∈ LinearMap.range (LinearMap.rTensor Chat AX.subtype)) ∧
    (∀ t ∈ LinearMap.range (LinearMap.rTensor Chat VX.subtype),
      κ t ∈ LinearMap.range (LinearMap.rTensor Chat VX.subtype)) ∧
    ∀ (β : M) (I : V →₀ ℕ),
      (∀ x ∈ AX, C β I x ∈ AX) ∧
      (∀ p q (x : X), x ∈ piece p q →
        C β I x ∈ ⨆ (p' : ℕ) (q' : ℕ),
          if (p' : ℤ) - q' = (p : ℤ) - q then piece p' q' else ⊥) := by
  intro T X V M Chat HC' compareC uliftC toX d piece κ coefficient C AX VX
  have hsep : ∀ f : Chat, (∀ j : M × (V →₀ ℕ), coefficient j.1 j.2 f = 0) → f = 0 := by
    intro f hf
    refine TauCeti.NovikovSeries.ext fun β => MvPowerSeries.ext fun I => ?_
    exact (hf (β, I)).trans (map_zero (MvPowerSeries.coeff I)).symm
  let H : Type := ⨁ r : ℕ, (Singular.Cohomology ℚ T r : Type)
  letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  let D : RationalHodgeStructure H := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
  let liftRational := DirectSum.congrLinearEquiv fun r : ℕ =>
    let rawToTauCeti :=
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) r).mapIso
        (bettiHcCochainIso ℚ T).symm
    rawToTauCeti.toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).symm.toLinearEquiv
  let E0 : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC' :=
    (liftRational.baseChange ℚ ℂ _ _).trans
      (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
  let P : ℕ → ℕ → Submodule ℂ (DirectSum ℕ HC') := fun p q =>
    (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p q).map
      (DirectSum.lof ℂ ℕ HC' (p + q))
  have hW := hodgeWeightSpaces Y
  have hpieces : ∀ p q : ℤ, (D.piece (p, q)).map E0.toLinearMap =
      if 0 ≤ p ∧ 0 ≤ q then P p.toNat q.toNat else ⊥ := hW.1
  have hfixedA : (Offline.hodgeGroupComplexFixedSubspace H D).map E0.toLinearMap =
      (hodgeClassSpaces Y).1.1 := hW.2.2.1
  have hwt : ∀ w : ℤ, {x : DirectSum ℕ HC' | ∀ z : Circle,
      E0 (D.complexWeightAction z (E0.symm x)) = (z : ℂ) ^ w • x} =
      ↑(⨆ (p : ℕ) (q : ℕ), if (p : ℤ) - q = w then P p q else ⊥) := hW.2.2.2
  have h3 : ∀ (p q : ℕ) (z : Circle) (x : DirectSum ℕ HC'), x ∈ P p q →
      E0 (hodgeGroupComplexPointActionHom H D
        (Offline.hodgeGroupComplexCirclePointHom H D z) (E0.symm x)) =
        (z : ℂ) ^ ((p : ℤ) - q) • x := (hodgeWeightRestrictionChild3 Y).1
  have hρ : ∀ (z : Circle) (v : ℂ ⊗[ℚ] H), hodgeGroupComplexPointActionHom H D
      (Offline.hodgeGroupComplexCirclePointHom H D z) v = D.complexWeightAction z v :=
    fun z v => eq_complexWeightAction_of_pieces D E0 _ z P hpieces
      (fun p q x hx => h3 p q z x hx) v
  have hAiff : ∀ y, y ∈ (hodgeClassSpaces Y).1.1 ↔
      ∀ g, E0 (hodgeGroupComplexPointActionHom H D g (E0.symm y)) = y := by
    intro y
    rw [← hfixedA]
    constructor
    · rintro ⟨u, hu, rfl⟩ g
      have hg := (Offline.mem_hodgeGroupComplexFixedSubspace_iff H D u).1 hu g
      simp [hg]
    · intro h
      refine ⟨E0.symm y, (Offline.mem_hodgeGroupComplexFixedSubspace_iff H D _).2 fun g =>
        E0.injective (by simpa using h g), by simp⟩
  have hEuler := restrictedEulerClass_eq_coefficient_form Y A s m φ deg hunit k hk
  simp only [← ulift_total_comparison_eq Y] at hEuler
  have hchild := restrictedEulerCoefficient_hodge_commute Y A hA s m hms φ deg hφ hunit hdeg2
    k hk L e
  let star := restrictedProduct Y A hA s m hms φ deg hφ hunit hdeg2
    (fun i hi => ⟨k ⟨i, hi⟩, (hk ⟨i, hi⟩).1, (hk ⟨i, hi⟩).2⟩) L e
  let Cε : X ⊗[ℂ] Chat → M → (V →₀ ℕ) → X → X := fun ε β I v =>
    TensorProduct.rid ℂ X
      (TensorProduct.map LinearMap.id (coefficient β I) (star ε (v ⊗ₜ[ℂ] (1 : Chat))))
  let gX := fun g => ((E0.trans toX).symm.trans (hodgeGroupComplexPointActionHom H D g)).trans
    (E0.trans toX)
  have hcoef : ∀ (β : M) (I : V →₀ ℕ), IsLinearMap ℂ (C β I) ∧
      ∀ g, gX g ∘ C β I = C β I ∘ gX g :=
    Eq.subst (motive := fun ε => ∀ (β : M) (I : V →₀ ℕ), IsLinearMap ℂ (Cε ε β I) ∧
      ∀ g, gX g ∘ Cε ε β I = Cε ε β I ∘ gX g) hEuler.symm hchild
  have key : ∀ (β : M) (I : V →₀ ℕ), (∀ x ∈ AX, C β I x ∈ AX) ∧
      ∀ p q, ∀ x ∈ piece p q, C β I x ∈ ⨆ (p' : ℕ) (q' : ℕ),
        if (p' : ℤ) - q' = (p : ℤ) - q then piece p' q' else ⊥ := fun β I =>
    commuting_preserves_fixed_and_weights E0 toX
      (fun g => hodgeGroupComplexPointActionHom H D g) D.complexWeightAction
      (Offline.hodgeGroupComplexCirclePointHom H D) hρ _ hAiff P hwt (C β I) (hcoef β I).1
      (fun g x => congrFun ((hcoef β I).2 g) x)
  have hAX : ∀ (β : M) (I : V →₀ ℕ), ∀ x ∈ AX, C β I x ∈ AX := fun β I => (key β I).1
  have hweight : ∀ (β : M) (I : V →₀ ℕ) (p q : ℕ) (x : X), x ∈ piece p q →
      C β I x ∈ ⨆ (p' : ℕ) (q' : ℕ),
        if (p' : ℤ) - q' = (p : ℤ) - q then piece p' q' else ⊥ :=
    fun β I p q x hx => (key β I).2 p q x hx
  have hVeq : VX = ⨆ (p : ℕ) (q : ℕ) (_ : p = q + 2), piece p q := by
    change ((⨆ (p : ℕ) (q : ℕ) (_ : p = q + 2), P p q : Submodule ℂ (DirectSum ℕ HC'))).map
      toX.toLinearMap = _
    simp only [Submodule.map_iSup]
    rfl
  have hVX : ∀ (β : M) (I : V →₀ ℕ), ∀ x ∈ VX, C β I x ∈ VX := by
    intro β I
    let Cl : X →ₗ[ℂ] X := (hcoef β I).1.mk' (C β I)
    have hle : VX ≤ VX.comap Cl := by
      conv_lhs => rw [hVeq]
      refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq x hx => ?_
      have hx' := hweight β I p q x hx
      refine (show (⨆ (p' : ℕ) (q' : ℕ),
          if (p' : ℤ) - q' = (p : ℤ) - q then piece p' q' else ⊥) ≤ VX from ?_) hx'
      refine iSup_le fun p' => iSup_le fun q' => ?_
      split_ifs with hw
      · have hp' : p' = q' + 2 := by omega
        rw [hVeq]
        exact le_iSup_of_le p' (le_iSup_of_le q' (le_iSup_of_le hp' le_rfl))
      · exact bot_le
    exact fun x hx => hle hx
  have hC : ∀ (β : M) (I : V →₀ ℕ) (x : X),
      TensorProduct.rid ℂ X
        (TensorProduct.map LinearMap.id (coefficient β I) (κ (x ⊗ₜ[ℂ] (1 : Chat)))) = C β I x :=
    fun _ _ _ => rfl
  clear_value C AX VX
  have hChatComm : SMulCommClass ℂ
      (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A))
      (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A)) :=
    Algebra.to_smulCommClass (R := ℂ)
      (A := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A))
  refine ⟨?_, ?_, fun β I => ⟨hAX β I, fun p q x hx => hweight β I p q x hx⟩⟩
  · refine range_rTensor_stable_of_coefficients (K := ℂ) (X := X)
        (R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A))
      (fun j : M × (V →₀ ℕ) => coefficient j.1 j.2) hsep AX κ ?_
    intro x hx j
    exact (hC j.1 j.2 x).symm ▸ hAX j.1 j.2 x hx
  · refine range_rTensor_stable_of_coefficients (K := ℂ) (X := X)
        (R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A))
      (fun j : M × (V →₀ ℕ) => coefficient j.1 j.2) hsep VX κ ?_
    intro x hx j
    exact (hC j.1 j.2 x).symm ▸ hVX j.1 j.2 x hx

end HodgeAtoms
