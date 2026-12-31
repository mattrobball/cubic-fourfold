module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.star_product
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Polynomial
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The direct-sum condition, for arbitrary coefficient maps. Let `Y` and `Z` have the Euler
triple-root property `P`, and fix data as in `P` for `Y` and for `Z`, with characteristic
polynomials `f_Y, g_Y` over `Ĉ_Y` and `f_Z, g_Z` over `Ĉ_Z`. Let `R_Y`, `R_Z` be
commutative rings with injective maps into `Ĉ_Y`, `Ĉ_Z` through which the coefficients
factor (lifts `f'_Y, …` with `f'_Y ↦ f_Y`, …; e.g. subrings), let `S` be a
`ℚ`-algebra domain and `ψ_Y : R_Y → S`, `ψ_{Z,j} : R_Z → S` (`0 ≤ j ≤ r - 2`) ring maps. Then
`F = ψ_Y(f_Y) ∏_j ψ_{Z,j}(f_Z)` and `G = ψ_Y(g_Y) ∏_j ψ_{Z,j}(g_Z)` satisfy condition (★). -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.v1"]
theorem directSumCondition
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
        ∃ (hF : (fY'.map ψY * ∏ j, fZ'.map (ψZ j)).Monic)
          (hG : (gY'.map ψY * ∏ j, gZ'.map (ψZ j)).Monic),
          StarCondition (fY'.map ψY * ∏ j, fZ'.map (ψZ j))
            (gY'.map ψY * ∏ j, gZ'.map (ψZ j)) hF hG := by
  intro CY CZ fY gY fZ gZ RY RZ _ _ ιY ιZ hιY hιZ fY' gY' fZ' gZ' hfY hgY hfZ hgZ ψY ψZ
  let _ : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    Module.Finite.of_basis eY
  let _ : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) :=
    Module.Finite.of_basis eZ
  have sY := hY AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY
  have sZ := hZ AZ hAZ sZ mZ hmsZ φZ degZ hφZ hunitZ hdeg2Z hdegZ LZ eZ
  have hfYm : fY'.Monic := Polynomial.monic_of_injective (f := ιY) hιY
    (by rw [hfY]; exact baseChangeCharpoly_monic _ _ _)
  have hgYm : gY'.Monic := Polynomial.monic_of_injective (f := ιY) hιY
    (by rw [hgY]; exact baseChangeCharpoly_monic _ _ _)
  have hfZm : fZ'.Monic := Polynomial.monic_of_injective (f := ιZ) hιZ
    (by rw [hfZ]; exact baseChangeCharpoly_monic _ _ _)
  have hgZm : gZ'.Monic := Polynomial.monic_of_injective (f := ιZ) hιZ
    (by rw [hgZ]; exact baseChangeCharpoly_monic _ _ _)
  have sY' : StarCondition fY' gY' hfYm hgYm := by
    unfold StarCondition
    refine star_dvd_of_map_of_injective (R' := CY) ιY hιY hfYm hgYm ?_ ?_ ?_
    · rw [hfY, hgY]
      exact sY.1
    · rw [hfY, hgY]
      exact sY.2.1
    · rw [hfY, hgY]
      exact sY.2.2
  have sZ' : StarCondition fZ' gZ' hfZm hgZm := by
    unfold StarCondition
    refine star_dvd_of_map_of_injective (R' := CZ) ιZ hιZ hfZm hgZm ?_ ?_ ?_
    · rw [hfZ, hgZ]
      exact sZ.1
    · rw [hfZ, hgZ]
      exact sZ.2.1
    · rw [hfZ, hgZ]
      exact sZ.2.2
  let f : Fin (r - 1 + 1) → S[X] := fun i =>
    Fin.cases (fY'.map ψY) (fun j => fZ'.map (ψZ j)) i
  let g : Fin (r - 1 + 1) → S[X] := fun i =>
    Fin.cases (gY'.map ψY) (fun j => gZ'.map (ψZ j)) i
  have hf : ∀ i, (f i).Monic := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hfYm.map ψY
    · exact hfZm.map (ψZ j)
  have hg : ∀ i, (g i).Monic := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hgYm.map ψY
    · exact hgZm.map (ψZ j)
  have hstar : ∀ i, StarCondition (f i) (g i) (hf i) (hg i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (StarCondition.coefficient_hom ψY hfYm hgYm).2.2 sY'
    · exact (StarCondition.coefficient_hom (ψZ j) hfZm hgZm).2.2 sZ'
  obtain ⟨hF, hG, -, hst⟩ := star_product (Nat.succ_pos _) f g hf hg hstar
  have e1 : ∏ i, f i = fY'.map ψY * ∏ j, fZ'.map (ψZ j) := by
    rw [Fin.prod_univ_succ]
    rfl
  have e2 : ∏ i, g i = gY'.map ψY * ∏ j, gZ'.map (ψZ j) := by
    rw [Fin.prod_univ_succ]
    rfl
  refine ⟨e1 ▸ hF, e2 ▸ hG, ?_⟩
  unfold StarCondition at hst ⊢
  rw [← e1, ← e2]
  exact hst

end HodgeAtoms
