module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.delete_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import Mathlib.Data.Fin.Tuple.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum Simplicial

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

set_option backward.isDefEq.respectTransparency false

/-- Evaluating a function after appending two lists is appending the two lists of values. -/
theorem finAppend_apply_comp {X Y : Type*} {r m : ℕ} (q : X → Y) (f : Fin r → X)
    (g : Fin m → X) (x : Fin (r + m)) :
    q (Fin.append f g x) = Fin.append (fun i => q (f i)) (fun b => q (g b)) x := by
  refine Fin.addCases (fun i => ?_) (fun b => ?_) x
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

/-- Omitting a position of the second list from an appended list omits that position from the
second list. -/
theorem finAppend_succAbove_natAdd {X : Type*} {r m : ℕ} (f : Fin r → X)
    (g : Fin (m + 1) → X) (a : Fin (m + 1)) (x : Fin (r + m)) :
    Fin.append f g ((show Fin (r + m + 1) from Fin.natAdd r a).succAbove x) =
      Fin.append f (fun b => g (a.succAbove b)) x := by
  refine Fin.addCases (fun i => ?_) (fun b => ?_) x
  · have h : (show Fin (r + m + 1) from Fin.natAdd r a).succAbove (Fin.castAdd m i) =
        Fin.castAdd (m + 1) i := by
      apply Fin.ext
      have hi := i.isLt
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · change i.val < r + a.val
        omega
    rw [h, Fin.append_left, Fin.append_left]
  · have h : (show Fin (r + m + 1) from Fin.natAdd r a).succAbove (Fin.natAdd r b) =
        Fin.natAdd r (a.succAbove b) := by
      apply Fin.ext
      by_cases hlt : b.val < a.val
      · rw [Fin.succAbove_of_castSucc_lt a b hlt, Fin.succAbove_of_castSucc_lt]
        · rfl
        · change r + b.val < r + a.val
          omega
      · rw [Fin.succAbove_of_le_castSucc a b (not_lt.mp hlt), Fin.succAbove_of_le_castSucc]
        · rfl
        · change r + a.val ≤ r + b.val
          have := not_lt.mp hlt
          omega
    rw [h, Fin.append_right, Fin.append_right]

/-- Deleting one divisor insertion at any position in a list prefixed by the three fixed
insertions multiplies the numerical primary correlator by its numerical pairing. -/
theorem numericalPrimaryCorrelator_append_delete
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (N : ℕ)
    [SmoothOfRelativeDimension N Y.over.hom]
    [IsLocallyNoetherian Y.over.left]
    [LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ))]
    [T2Space (ComplexPoint Y.over)]
    [SecondCountableTopology (ComplexPoint Y.over)]
    (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (d : effectiveNumericalCurveClasses Y.over.hom)
    (i j k : Fin (L + 1)) (m : ℕ) (ℓ : Fin (m + 1) → Fin (L + 1))
    (a : Fin (m + 1))
    (δ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (hdeg : deg (ℓ a) = 2)
    (hγdiv : bulkCorrelatorInsertion Y φ (ℓ a) =
      DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 δ) :
    let H : ℕ → Type := fun r =>
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let γ : Fin (L + 1) → ⨁ r : ℕ, H r := fun t => bulkCorrelatorInsertion Y φ t
    let pair := (numericalPairing Y.over N).2.choose
    numericalPrimaryCorrelator Y (3 + (m + 1)) d
        (Fin.append ![γ i, γ j, γ k] (fun b => γ (ℓ b))) =
      pair δ d.1 *
        numericalPrimaryCorrelator Y (3 + m) d
          (Fin.append ![γ i, γ j, γ k] (fun b => γ (ℓ (a.succAbove b)))) := by
  intro H γ pair
  classical
  let seed : Fin (3 + (m + 1)) → Fin (L + 1) := Fin.append (m := 3) ![i, j, k] ℓ
  let degT : Fin (3 + m + 1) → ℕ := fun x => deg (seed x)
  let c : ∀ x, H (degT x) := fun x =>
    DirectSum.component ℂ ℕ H (degT x) (γ (seed x))
  let Fbig : ∀ r, ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r) →+ H r := fun r =>
    (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).hom.hom.toAddMonoidHom.comp
      (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y.over))).1.2.1 r).hom.toAddMonoidHom.comp
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).inv.hom.toAddMonoidHom.comp
          (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) r).hom.hom.toAddMonoidHom))
  have hγhom : ∀ t : Fin (L + 1), γ t = DirectSum.of H (deg t)
      (DirectSum.component ℂ ℕ H (deg t) (γ t)) := by
    intro t
    have h1 : γ t = DirectSum.map Fbig (φ t) := rfl
    have h3 : γ t = DirectSum.of H (deg t) (γ t (deg t)) := by
      obtain ⟨x, hx⟩ := hφ t
      have hγval : γ t (deg t) = Fbig (deg t) x := by
        rw [h1, hx, DirectSum.map_apply, DirectSum.of_eq_same]
      rw [hγval, h1, hx, DirectSum.map_of]
    rw [h3]
    congr 1
    exact (DirectSum.of_eq_same (deg t) (γ t (deg t))).symm
  let p : Fin (3 + m + 1) := Fin.natAdd 3 a
  have hseed_p : seed p = ℓ a := Fin.append_right (m := 3) _ _ _
  have hdegp : degT p = 2 := (congrArg deg hseed_p).trans hdeg
  have hvec : (fun r : Fin 3 => γ (![i, j, k] r)) = ![γ i, γ j, γ k] := by
    funext r
    fin_cases r <;> rfl
  have hfull : (fun x : Fin (3 + m + 1) => DirectSum.of H (degT x) (c x)) =
      Fin.append (m := 3) ![γ i, γ j, γ k] (fun b => γ (ℓ b)) := by
    funext x
    refine (hγhom (seed x)).symm.trans ((finAppend_apply_comp γ ![i, j, k] ℓ x).trans ?_)
    rw [hvec]
  have hred : (fun x : Fin (3 + m) =>
        DirectSum.of H (degT (p.succAbove x)) (c (p.succAbove x))) =
      Fin.append (m := 3) ![γ i, γ j, γ k] (fun b => γ (ℓ (a.succAbove b))) := by
    funext x
    refine (hγhom (seed (p.succAbove x))).symm.trans ?_
    refine (congrArg γ (finAppend_succAbove_natAdd ![i, j, k] ℓ a x)).trans ?_
    refine (finAppend_apply_comp γ ![i, j, k] (fun b => ℓ (a.succAbove b)) x).trans ?_
    rw [hvec]
  have hcp : hdegp ▸ c p = δ := by
    have hT : DirectSum.of H (degT p) (c p) = DirectSum.of H (2 : ℕ) (hdegp ▸ c p) :=
      Eq.rec (motive := fun b hb =>
        DirectSum.of H (degT p) (c p) = DirectSum.of H b (hb ▸ c p)) rfl hdegp
    have hE : DirectSum.of H (degT p) (c p) = DirectSum.of H (2 : ℕ) δ :=
      (hγhom (seed p)).symm.trans ((congrArg γ hseed_p).trans hγdiv)
    exact DirectSum.of_injective (2 : ℕ) (hT.symm.trans hE)
  have hdel := numericalPrimaryCorrelator_delete_divisor Y A hA N (n := 3 + m)
    (by omega) d degT c p hdegp
  refine (congrArg (numericalPrimaryCorrelator Y (3 + m + 1) d) hfull.symm).trans
    (hdel.trans ?_)
  exact congrArg₂ (fun u v => pair u d.1 * numericalPrimaryCorrelator Y (3 + m) d v) hcp hred

/-- The concrete version of `numericalPrimaryCorrelator_append_delete` for the divisor class
attached to a degree-two basis label. -/
theorem numericalPrimaryCorrelator_append_divisor_delete
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (N : ℕ)
    [SmoothOfRelativeDimension N Y.over.hom]
    [IsLocallyNoetherian Y.over.left]
    [LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ))]
    [T2Space (ComplexPoint Y.over)]
    [SecondCountableTopology (ComplexPoint Y.over)]
    (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (d : effectiveNumericalCurveClasses Y.over.hom)
    (i j k : Fin (L + 1)) (m : ℕ) (ℓ : Fin (m + 1) → Fin (L + 1))
    (a : Fin (m + 1)) (hdiv : ℓ a ≠ 0 ∧ deg (ℓ a) = 2) :
    let H : ℕ → Type := fun r =>
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let γ : Fin (L + 1) → ⨁ r : ℕ, H r := fun t => bulkCorrelatorInsertion Y φ t
    let pair := (numericalPairing Y.over N).2.choose
    let D := {t : Fin (L + 1) // t ≠ 0 ∧ deg t = 2}
    let divisorClass := fun t : D =>
      let x := DirectSum.component ℚ ℕ
        (fun r : ℕ => ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r))
        2 (φ t.1)
      let xQ := (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) 2).hom x
      let xLift := (HomologicalComplex.homologyMapIso
        (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y.over))).1 2).inv.hom xQ
      let yLift := (complexCoefficients (ComplexPoint Y.over) 2).1.1 xLift
      (HomologicalComplex.homologyMapIso
        (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y.over))).1 2).hom.hom yLift
    numericalPrimaryCorrelator Y (3 + (m + 1)) d
        (Fin.append ![γ i, γ j, γ k] (fun b => γ (ℓ b))) =
      pair (divisorClass ⟨ℓ a, hdiv⟩) d.1 *
        numericalPrimaryCorrelator Y (3 + m) d
          (Fin.append ![γ i, γ j, γ k] (fun b => γ (ℓ (a.succAbove b)))) := by
  intro H γ pair D divisorClass
  classical
  let X : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
  let t : Fin (L + 1) := ℓ a
  obtain ⟨xa, hxa2⟩ : ∃ xa, φ t =
      DirectSum.of (fun r : ℕ => ↥(Singular.Cohomology ℚ X r)) 2 xa := by
    have h := hφ t
    rw [show deg t = 2 from hdiv.2] at h
    exact h
  have hcomp : DirectSum.component ℚ ℕ
      (fun r : ℕ => ↥(Singular.Cohomology ℚ X r)) 2 (φ t) = xa := by
    rw [hxa2]
    change (DirectSum.of (fun r : ℕ => ↥(Singular.Cohomology ℚ X r)) 2 xa) 2 = xa
    exact DirectSum.of_eq_same (β := fun r : ℕ => ↥(Singular.Cohomology ℚ X r)) 2 xa
  have hFdiv :
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).hom.hom
          (((rationalToComplexBettiCoefficients X).1.2.1 2).hom
            ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).inv.hom
              ((cochainModelComparison ℚ X 2).hom xa))) =
        divisorClass ⟨t, hdiv⟩ := by
    dsimp only [divisorClass]
    rw [hcomp]
    have hQ : (actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).inv.hom
        ((cochainModelComparison ℚ X 2).hom xa) =
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ X).1 2).inv.hom
          ((cochainModelComparison ℚ X 2).hom xa) := by
      rw [actualComplexPointSingularCohomologyULiftIso_eq_mapIso]
      rfl
    have hC : (actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).hom.hom =
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ X).1 2).hom.hom := by
      rw [actualComplexPointSingularCohomologyULiftIso_eq_mapIso]
      rfl
    rw [hQ, hC]
    have hJ : (complexCoefficients (ComplexPoint Y.over) 2).1.1
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ X).1 2).inv.hom
          ((cochainModelComparison ℚ X 2).hom xa)) =
        ((rationalToComplexBettiCoefficients X).1.2.1 2).hom
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ X).1 2).inv.hom
            ((cochainModelComparison ℚ X 2).hom xa)) := by
      simp only [complexCoefficients]
      rfl
    rw [hJ]
    rfl
  have hγdiv : bulkCorrelatorInsertion Y φ (ℓ a) =
      DirectSum.of H 2 (divisorClass ⟨ℓ a, hdiv⟩) := by
    rw [bulkCorrelatorInsertion_eq_def, hxa2, DirectSum.map_of]
    exact congrArg (DirectSum.of H 2) hFdiv
  exact numericalPrimaryCorrelator_append_delete Y A hA N L φ deg hφ d i j k m ℓ a
    (divisorClass ⟨ℓ a, hdiv⟩) hdiv.2 hγdiv

end HodgeAtoms
