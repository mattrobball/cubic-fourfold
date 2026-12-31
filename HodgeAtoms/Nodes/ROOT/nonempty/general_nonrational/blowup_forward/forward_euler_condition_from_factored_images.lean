module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.v1
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom_injective
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Polynomial
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- For chosen Euler data on a base and a center satisfying the triple-root property,
the two simultaneous characteristic polynomial factorizations in a common domain
imply the three divisibilities after any coefficient extension of the source,
provided its comparison map to that domain is injective. -/
@[blueprint "forward_euler_condition_from_factored_images"]
theorem forwardEulerCondition_of_factoredImages
    (Y Z : SmoothProjectiveComplexVariety)
    (hY : TripleRootProperty Y) (hZ : TripleRootProperty Z)
    (AY : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hAY : IsAmple Y.scheme AY) (sY mY : ℕ) (hmsY : mY ≤ sY)
    (φY : Module.Basis (Fin (sY + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (degY : Fin (sY + 1) → ℕ)
    (hφY : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      degY j = 2 * p ∧
        (φY j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunitY : (φY 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2Y : ∀ i : Fin (sY + 1), 1 ≤ i.val → i.val ≤ mY → degY i = 2)
    (hdegY : ∀ i : Fin (sY + 1), mY < i.val → ∃ k : ℕ, 2 ≤ k ∧ degY i = 2 * k)
    (LY : ℕ)
    (eY : Module.Basis (Fin (LY + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme)
    (hAZ : IsAmple Z.scheme AZ) (sZ mZ : ℕ) (hmsZ : mZ ≤ sZ)
    (φZ : Module.Basis (Fin (sZ + 1)) ℂ (hodgeClassSpaces Z).1.1)
    (degZ : Fin (sZ + 1) → ℕ)
    (hφZ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Z p)),
      degZ j = 2 * p ∧
        (φZ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Z.analyticPoint (2 * p)).1.1 a))
    (hunitZ : (φZ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Z.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z.analyticPoint))))
    (hdeg2Z : ∀ i : Fin (sZ + 1), 1 ≤ i.val → i.val ≤ mZ → degZ i = 2)
    (hdegZ : ∀ i : Fin (sZ + 1), mZ < i.val → ∃ k : ℕ, 2 ≤ k ∧ degZ i = 2 * k)
    (LZ : ℕ)
    (eZ : Module.Basis (Fin (LZ + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n))
    (r : ℕ) (S : Type*) [CommRing S] [IsDomain S] [Algebra ℚ S] :
    haveI : FiniteDimensional ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
      Module.Finite.of_basis eY
    haveI : FiniteDimensional ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) :=
      Module.Finite.of_basis eZ
    let CY := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (sY + 1) // mY < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap AY)
    let CZ := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (sZ + 1) // mZ < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Z.structureMap))
        (energyOnEffectiveNumericalClasses Z.structureMap AZ)
    let fY : CY[X] := baseChangeCharpoly (K := ℂ) (R := CY)
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (transportedHodgeSpaces Y).1 (scalarFirstEulerOperator Y AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY)
        (scalarFirstEulerOperator_invariant Y AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY).1
    let gY : CY[X] := baseChangeCharpoly (K := ℂ) (R := CY)
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (transportedHodgeSpaces Y).2 (scalarFirstEulerOperator Y AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY)
        (scalarFirstEulerOperator_invariant Y AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY).2
    let fZ : CZ[X] := baseChangeCharpoly (K := ℂ) (R := CZ)
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n))
        (transportedHodgeSpaces Z).1 (scalarFirstEulerOperator Z AZ hAZ sZ mZ hmsZ φZ degZ hφZ hunitZ hdeg2Z hdegZ LZ eZ)
        (scalarFirstEulerOperator_invariant Z AZ hAZ sZ mZ hmsZ φZ degZ hφZ hunitZ hdeg2Z hdegZ LZ eZ).1
    let gZ : CZ[X] := baseChangeCharpoly (K := ℂ) (R := CZ)
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n))
        (transportedHodgeSpaces Z).2 (scalarFirstEulerOperator Z AZ hAZ sZ mZ hmsZ φZ degZ hφZ hunitZ hdeg2Z hdegZ LZ eZ)
        (scalarFirstEulerOperator_invariant Z AZ hAZ sZ mZ hmsZ φZ degZ hφZ hunitZ hdeg2Z hdegZ LZ eZ).2
    ∀ (RY RZ : Type) [CommRing RY] [CommRing RZ] (ιY : RY →+* CY) (ιZ : RZ →+* CZ),
      Function.Injective ιY → Function.Injective ιZ →
      ∀ (fY' gY' : RY[X]) (fZ' gZ' : RZ[X]),
      fY'.map ιY = fY → gY'.map ιY = gY → fZ'.map ιZ = fZ → gZ'.map ιZ = gZ →
      ∀ (ψY : RY →+* S) (ψZ : Fin (r - 1) → RZ →+* S),
        ∀ {RB CB : Type*} [CommRing RB] [CommRing CB] (ψB : RB →+* S) (ιB : RB →+* CB),
          Function.Injective ψB → ∀ (fB gB : RB[X]),
          fB.map ψB = fY'.map ψY * ∏ j, fZ'.map (ψZ j) →
          gB.map ψB = gY'.map ψY * ∏ j, gZ'.map (ψZ j) →
          ∃ (hf : (fB.map ιB).Monic) (hg : (gB.map ιB).Monic),
            StarCondition (fB.map ιB) (gB.map ιB) hf hg := by
  intro CY CZ fY gY fZ gZ RY RZ _ _ ιY ιZ hιY hιZ fY' gY' fZ' gZ' hfY hgY hfZ hgZ ψY ψZ
    RB CB _ _ ψB ιB hψB fB gB hf hg
  obtain ⟨hF, hG, hprod⟩ :=
    directSumCondition Y Z hY hZ AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY
      AZ hAZ sZ mZ hmsZ φZ degZ hφZ hunitZ hdeg2Z hdegZ LZ eZ r S
      RY RZ ιY ιZ hιY hιZ fY' gY' fZ' gZ' hfY hgY hfZ hgZ ψY ψZ
  have hfB : fB.Monic := Polynomial.monic_of_injective (f := ψB) hψB (by simpa only [hf] using hF)
  have hgB : gB.Monic := Polynomial.monic_of_injective (f := ψB) hψB (by simpa only [hg] using hG)
  have hmap : StarCondition (fB.map ψB) (gB.map ψB) (hfB.map ψB) (hgB.map ψB) := by
    simpa only [hf, hg] using hprod
  have hsource : StarCondition fB gB hfB hgB :=
    star_dvd_of_map_of_injective ψB hψB hfB hgB hmap.1 hmap.2.1 hmap.2.2
  exact ⟨hfB.map ιB, hgB.map ιB, (StarCondition.coefficient_hom ιB hfB hgB).2.2 hsource⟩

end HodgeAtoms

