module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix_chosen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.ambient_entry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.euler_class_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.transport

public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The chosen ambient Euler matrix has the finite correlator expansion with its integral
Euler weights. The row coordinate is read in the primal basis, the output vector in its dual. -/
theorem translatedEulerAmbientMatrixChosen_entry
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
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a)
    (ret : Fin (s + 1) → Fin (L + 1))
    (hret : ∀ i, (quantumPoincareBasis Y φQ).1 (ret i) = complexPointULiftToBetti Y.over (φ i).val)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ)
    (hk : ∀ i, 2 ≤ k i ∧ deg i.1 = 2 * k i)
    (l j : Fin (L + 1)) :
    let V := Option {i : Fin (s + 1) // m < i.val}
    let R := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let coord : V → R := fun v => TauCeti.NovikovSeries.single 0 (MvPowerSeries.X v)
    let c₁ := DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
      2 (complexifiedTangentChernClass Y)
    let e := (quantumPoincareBasis Y φQ).1
    let dual := (quantumPoincareBasis Y φQ).2.1
    ((translatedEulerAmbientMatrixChosen Y A hA s m hms φ deg hφ hunit hdeg2 hdeg
      L φQ eQ hQ) l j).val =
      ∑ i, ∑ t, (algebraMap ℂ R (e.repr c₁ i) + (if i = ret 0 then coord none else 0) +
        ∑ p : {i : Fin (s + 1) // m < i.val},
          if i = ret p.1 then ((1 : ℤ) - (k p : ℤ)) • coord (some p) else 0) *
        restrictedCorrelatorSeries Y A hA s m φ (e i) (e j) (e t) *
        algebraMap ℂ R (e.repr (dual t) l) := by
  intro V R coord c₁ e dual
  let X := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
  let c : X →ₗ[ℂ] X →ₗ[ℂ] X →ₗ[ℂ] R :=
    e.constr ℂ (fun a => e.constr ℂ (fun b =>
      e.constr ℂ (fun t => restrictedCorrelatorSeries Y A hA s m φ (e a) (e b) (e t))))
  let w : Fin (L + 1) → R := fun i =>
    algebraMap ℂ R (e.repr c₁ i) + (if i = ret 0 then coord none else 0) +
      ∑ p : {i : Fin (s + 1) // m < i.val},
        if i = ret p.1 then ((1 : ℤ) - (k p : ℤ)) • coord (some p) else 0
  let M := translatedEulerAmbientMatrixChosen Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L φQ eQ hQ
  have hE := translatedEulerClass_coordinates Y A s m φ deg hunit k hk e ret hret
  have hM := translatedEulerAmbientMatrixChosen_flip Y A hA s m hms φ deg hφ hunit hdeg2 hdeg
    L φQ eQ hQ
  have hc : ∀ i j t : Fin (L + 1),
      c (e i) (e j) (e t) =
        restrictedCorrelatorSeries Y A hA s m φ (e i) (e j) (e t) := by
    intro i j t
    dsimp only [c]
    have h1 : (e.constr ℂ (fun a => e.constr ℂ (fun b =>
        e.constr ℂ (fun t => restrictedCorrelatorSeries Y A hA s m φ (e a) (e b) (e t))))) (e i) =
        e.constr ℂ (fun b => e.constr ℂ (fun t =>
          restrictedCorrelatorSeries Y A hA s m φ (e i) (e b) (e t))) :=
      Module.Basis.constr_basis (b := e) (S := ℂ)
        (f := fun a => e.constr ℂ (fun b => e.constr ℂ (fun t =>
          restrictedCorrelatorSeries Y A hA s m φ (e a) (e b) (e t)))) i
    rw [h1]
    have h2 : (e.constr ℂ (fun b => e.constr ℂ (fun t =>
        restrictedCorrelatorSeries Y A hA s m φ (e i) (e b) (e t)))) (e j) =
        e.constr ℂ (fun t => restrictedCorrelatorSeries Y A hA s m φ (e i) (e j) (e t)) :=
      Module.Basis.constr_basis (b := e) (S := ℂ)
        (f := fun b => e.constr ℂ (fun t =>
          restrictedCorrelatorSeries Y A hA s m φ (e i) (e b) (e t))) j
    rw [h2]
    exact Module.Basis.constr_basis (b := e) (S := ℂ)
      (f := fun t => restrictedCorrelatorSeries Y A hA s m φ (e i) (e j) (e t)) t
  have hd : dual = (canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 e :=
    quantumPoincareBasis_dual Y φQ
  have hmain := translatedEulerAmbientEntry (R := R) e (canonicalPoincarePairing Y).1
    (canonicalPoincarePairing Y).2 c (restrictedEulerClass Y A s m φ deg) w hE
    (fun a b => (M a b).val) hM l j
  rw [hd]
  refine hmain.trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  dsimp only [w]
  rw [hc i j t]

end HodgeAtoms
