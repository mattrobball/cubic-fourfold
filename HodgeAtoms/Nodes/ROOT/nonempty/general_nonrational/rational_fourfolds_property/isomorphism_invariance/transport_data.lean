module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.ample_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.novikov_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.hodge_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.euler_operator_intertwining
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.base_change_charpoly_transport
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Topology.Algebra.Order.Module

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Pullback along a compatible isomorphism transports the ample line bundle up to
isomorphism and both bases at the same indices. A coefficient-ring isomorphism identifies
the two characteristic polynomials, and the second polynomials have equal natural degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data"]
theorem isomorphismTransportData
    (Y Y' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    (A' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme)
    (hA' : IsAmple Y'.scheme A') (s m : ℕ) (hms : m ≤ s)
    (φ' : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y').1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ' : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y' p)),
      deg j = 2 * p ∧
        (φ' j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y'.analyticPoint (2 * p)).1.1 a))
    (hunit' : (φ' 0).val = DirectSum.of _ 0
      ((singularCohomologyULiftEquiv ℂ (TopCat.of Y'.analyticPoint) 0).symm
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y'.analyticPoint))))
    (hdeg2' : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg' : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (eb' : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n)) :
    haveI : FiniteDimensional ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n) := Module.Finite.of_basis eb'
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    ∃ (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
      (hA : IsAmple Y.scheme A)
      (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
      (hφ : ∀ j, ∃ (p : ℕ)
        (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
        deg j = 2 * p ∧
          (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
      (hunit : (φ 0).val = DirectSum.of _ 0
        ((singularCohomologyULiftEquiv ℂ (TopCat.of Y.analyticPoint) 0).symm
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
      (eb : Module.Basis (Fin (L + 1)) ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)),
    haveI : FiniteDimensional ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) := Module.Finite.of_basis eb
    ∃ (Φ : (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A)) ≃+*
      (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y'.structureMap))
        (energyOnEffectiveNumericalClasses Y'.structureMap A')))
      (hf : Polynomial.map Φ.toRingHom
        (baseChangeCharpoly (K := ℂ)
          (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A)))
          (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
          (transportedHodgeSpaces Y).1
          (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb)
          (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb).1)
        = baseChangeCharpoly (K := ℂ)
          (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y'.structureMap))
            (energyOnEffectiveNumericalClasses Y'.structureMap A')))
          (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n))
          (transportedHodgeSpaces Y').1
          (scalarFirstEulerOperator Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb')
          (scalarFirstEulerOperator_invariant Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb').1)
      (hg : Polynomial.map Φ.toRingHom
        (baseChangeCharpoly (K := ℂ)
          (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A)))
          (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
          (transportedHodgeSpaces Y).2
          (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb)
          (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb).2)
        = baseChangeCharpoly (K := ℂ)
          (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y'.structureMap))
            (energyOnEffectiveNumericalClasses Y'.structureMap A')))
          (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n))
          (transportedHodgeSpaces Y').2
          (scalarFirstEulerOperator Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb')
          (scalarFirstEulerOperator_invariant Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb').2)
      (hdeg_nat : (baseChangeCharpoly (K := ℂ)
          (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A)))
          (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
          (transportedHodgeSpaces Y).2
          (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb)
          (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb).2).natDegree
        = (baseChangeCharpoly (K := ℂ)
          (R := (TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y'.structureMap))
            (energyOnEffectiveNumericalClasses Y'.structureMap A')))
          (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n))
          (transportedHodgeSpaces Y').2
          (scalarFirstEulerOperator Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb')
          (scalarFirstEulerOperator_invariant Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb').2).natDegree),
    Nonempty (A.obj ≅ ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A').obj) ∧
      (∀ j, (φ j).val =
        DirectSum.lmap (fun n =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
            (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom) (φ' j).val) ∧
      (∀ j, eb j = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n eTop) (eb' j)) := by
  intro eTop
  let _ : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n) :=
    Module.Finite.of_basis eb'
  let eULift := DirectSum.lmap (fun n =>
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
      (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom)
  let eBetti := DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n eTop)
  have hA : IsAmple Y.scheme ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A') :=
    isAmple_pullback_of_iso e A' hA'
  have hHodge := hodgeTransport_of_iso Y Y' e he
  apply Exists.elim hHodge.1; intro eU heU
  apply Exists.elim hHodge.2.1; intro eB heB
  have hHdg_fwd := hHodge.2.2.2.2.1
  have hUnitULift := hHodge.2.2.2.2.2.1
  have hSpaces1 := hHodge.2.2.2.2.2.2.2.1.1
  have hTrans1 := hHodge.2.2.2.2.2.2.2.2.1
  have hTrans2 := hHodge.2.2.2.2.2.2.2.2.2
  let eHdg1 : (hodgeClassSpaces Y').1.1 ≃ₗ[ℂ] (hodgeClassSpaces Y).1.1 :=
    (eU.submoduleMap (hodgeClassSpaces Y').1.1).trans
      (LinearEquiv.ofEq _ _ (heU ▸ hSpaces1))
  let φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1 := φ'.map eHdg1
  have hφ_val : ∀ j, (φ j).val = eULift (φ' j).val := fun j =>
    (congrArg Subtype.val (Module.Basis.map_apply φ' eHdg1 j)).trans
      (LinearMap.congr_fun heU (φ' j).val)
  have hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a) :=
    fun j =>
      Exists.elim (hφ' j) fun p hp =>
      Exists.elim hp fun a' ha' =>
      Exists.elim (hHdg_fwd p a') fun a ha =>
      ⟨p, a, ha'.1,
        (hφ_val j).trans ((congrArg eULift ha'.2).trans
          ((DirectSum.lmap_of (fun n => (TopCat.singularCohomologyMap
              (R := ModuleCat.of ℂ (ULift.{0} ℂ))
              (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom) (2 * p)
            ((complexCoefficients Y'.analyticPoint (2 * p)).1.1 a')).trans (congrArg _ ha)))⟩
  have hunit : (φ 0).val = DirectSum.of _ 0
      ((singularCohomologyULiftEquiv ℂ (TopCat.of Y.analyticPoint) 0).symm
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))) :=
    (hφ_val 0).trans ((congrArg eULift hunit').trans
      ((DirectSum.lmap_of (fun n => (TopCat.singularCohomologyMap
          (R := ModuleCat.of ℂ (ULift.{0} ℂ))
          (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom) 0 _).trans
        (congrArg _ hUnitULift)))
  let eb : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    eb'.map eB
  have heb_eB : ∀ j, eb j = eB (eb' j) := fun j => Module.Basis.map_apply eb' eB j
  have heb_val : ∀ j, eb j = eBetti (eb' j) := fun j =>
    (heb_eB j).trans (LinearMap.congr_fun heB (eb' j))
  let _ : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    Module.Finite.of_basis eb
  let hOrderIso : Y.scheme ≃o Y'.scheme :=
    { toEquiv := e.hom.homeomorph.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [Scheme.le_iff_specializes]
        exact ⟨fun h => by
          have h' : e.hom.homeomorph b ⤳ e.hom.homeomorph a := h
          have h'' := h'.map e.hom.homeomorph.symm.continuous
          rwa [e.hom.homeomorph.symm_apply_apply, e.hom.homeomorph.symm_apply_apply] at h'',
          fun h => h.map e.hom.homeomorph.continuous⟩ }
  have hHeight : ∀ x : Y.scheme, Order.height (e.hom.base x) = Order.height x := fun x =>
    Order.height_orderIso hOrderIso x
  apply Exists.elim
    (effectiveNumericalCurveClasses_novikovIso Y.structureMap Y'.structureMap e he
      (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ))
  intro eCurve hCurve
  apply Exists.elim (hCurve.2.2 A')
  intro Φ hΦ
  apply Exists.elim
    (scalarFirstEulerOperator_iso_intertwining Y Y' e he A' hA' hA s m hms φ φ' deg
      hφ hφ' hunit hunit' hdeg2' hdeg' L eb eb' eB heB hφ_val heb_eB
      eCurve (fun x hx => ⟨by rw [hHeight x, hx], fun hmem => hCurve.1 x hx (by rw [hHeight x, hx]) hmem⟩)
        Φ hΦ.1 hΦ.2)
  intro Ψ hΨ
  have hf := baseChangeCharpoly_of_intertwining (K := ℂ)
    (R₁ := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A')))
    (R₂ := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y'.structureMap))
      (energyOnEffectiveNumericalClasses Y'.structureMap A'))
    (V₁ := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
    (V₂ := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n)
    Φ eB Ψ hΨ.1
    (scalarFirstEulerOperator Y ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A')
      hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb)
    (scalarFirstEulerOperator Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb')
    hΨ.2 (transportedHodgeSpaces Y).1 (transportedHodgeSpaces Y').1 (heB ▸ hTrans1)
    (scalarFirstEulerOperator_invariant Y
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A')
      hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb).1
    (scalarFirstEulerOperator_invariant Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb').1
  have hg := baseChangeCharpoly_of_intertwining (K := ℂ)
    (R₁ := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A')))
    (R₂ := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y'.structureMap))
      (energyOnEffectiveNumericalClasses Y'.structureMap A'))
    (V₁ := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
    (V₂ := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n)
    Φ eB Ψ hΨ.1
    (scalarFirstEulerOperator Y ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A')
      hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb)
    (scalarFirstEulerOperator Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb')
    hΨ.2 (transportedHodgeSpaces Y).2 (transportedHodgeSpaces Y').2 (heB ▸ hTrans2)
    (scalarFirstEulerOperator_invariant Y
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A')
      hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb).2
    (scalarFirstEulerOperator_invariant Y' A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb').2
  have hdeg_nat := (Polynomial.natDegree_map_eq_of_injective Φ.injective _).symm.trans
    (congrArg Polynomial.natDegree hg)
  exact ⟨(TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A',
    hA, φ, hφ, hunit, eb, Φ, hf, hg, hdeg_nat, ⟨Iso.refl _⟩, hφ_val, heb_val⟩

end HodgeAtoms
