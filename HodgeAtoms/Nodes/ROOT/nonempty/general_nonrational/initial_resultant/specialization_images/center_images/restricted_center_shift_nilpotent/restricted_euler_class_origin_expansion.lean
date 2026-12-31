module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_class_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.euler_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti.api
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The series coefficients of the origin polynomial `tPoly` expand in the
`NovikovSeries` basis using the three defining pieces of the restricted Euler class. -/
theorem tPolySeriesExpansion
    (Y : SmoothProjectiveComplexVariety)
    (ample : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (sH m : ℕ) (deg : Fin (sH + 1) → ℕ)
    (idx : Fin (sH + 1) ↪ Fin (L + 1)) (i : Fin (L + 1)) :
    let V := Option {i : Fin (sH + 1) // m < i.val}
    let b := (quantumPoincareBasis Y φ).1
    let c1X := DirectSum.of
      (fun r : ℕ => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r) 2
      (complexifiedTangentChernClass Y)
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap ample)
    let coeffToSeries : MvPolynomial V ℂ →ₗ[ℂ] MvPowerSeries V ℂ :=
      (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ)).toLinearMap
    let tPoly : Fin (L + 1) → MvPolynomial V ℂ := fun i =>
      MvPolynomial.C (b.repr c1X i) +
        (if i = 0 then MvPolynomial.X (none : V) else 0) +
        ∑ l : {i : Fin (sH + 1) // m < i.val},
          if idx l.1 = i then
            MvPolynomial.C ((1 : ℂ) - (deg l.1 : ℂ) / 2) * MvPolynomial.X (some l)
          else 0
    (TauCeti.NovikovSeries.single 0 (coeffToSeries (tPoly i)) : Cbar) =
      algebraMap ℂ Cbar (b.repr c1X i) +
        (if i = 0 then
          (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (none : V)) : Cbar)
         else 0) +
        ∑ l : {i : Fin (sH + 1) // m < i.val},
          if idx l.1 = i then
            (((1 : ℂ) - (deg l.1 : ℂ) / 2) •
              (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some l)) : Cbar))
          else 0 := by
  classical
  intro V b c1X Cbar coeffToSeries tPoly
  have hCmap : ∀ a : ℂ, coeffToSeries (MvPolynomial.C a) = MvPowerSeries.C a := by
    intro a
    change (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ))
      (MvPolynomial.C a) = MvPowerSeries.C a
    rw [MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.coe_C]
    rw [MvPowerSeries.map_C, Algebra.algebraMap_self_apply]
  have hsingle_sum : ∀ {β : Type} (s : Finset β) (f : β → MvPowerSeries V ℂ),
      (TauCeti.NovikovSeries.single 0 (∑ b ∈ s, f b) : Cbar) =
        ∑ b ∈ s, (TauCeti.NovikovSeries.single 0 (f b) : Cbar) := by
    intro β s f
    induction s using Finset.induction_on with
    | empty => simp [TauCeti.NovikovSeries.single_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        TauCeti.NovikovSeries.single_add, ih]
  have hsingle_C (a : ℂ) :
      (TauCeti.NovikovSeries.single 0 (MvPowerSeries.C a) : Cbar) =
        algebraMap ℂ Cbar a := by
    rw [TauCeti.NovikovSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self_apply]
  have hsingle_CX (w : ℂ) (v0 : V) :
      (TauCeti.NovikovSeries.single 0 (MvPowerSeries.C w * MvPowerSeries.X v0) : Cbar) =
        w • (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X v0) : Cbar) := by
    rw [TauCeti.NovikovSeries.smul_single]
    congr 1
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hX (v0 : V) : coeffToSeries (MvPolynomial.X v0) = MvPowerSeries.X v0 := by
    change (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ))
      (MvPolynomial.X v0) = MvPowerSeries.X v0
    rw [MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.coe_X,
      MvPowerSeries.map_X]
  have hCX (c : ℂ) (v0 : V) :
      coeffToSeries (MvPolynomial.C c * MvPolynomial.X v0) =
        MvPowerSeries.C c * MvPowerSeries.X v0 := by
    change (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ))
      (MvPolynomial.C c * MvPolynomial.X v0) = _
    rw [map_mul]
    change coeffToSeries (MvPolynomial.C c) * coeffToSeries (MvPolynomial.X v0) = _
    rw [hCmap c, hX v0]
  have hcoeff_eq : coeffToSeries (tPoly i) =
      MvPowerSeries.C (b.repr c1X i) +
        (if i = 0 then MvPowerSeries.X (none : V) else 0) +
        ∑ l : {i : Fin (sH + 1) // m < i.val},
          if idx l.1 = i then
            MvPowerSeries.C ((1 : ℂ) - (deg l.1 : ℂ) / 2) *
              MvPowerSeries.X (some l)
          else 0 := by
    simp only [tPoly, map_add, map_sum, hCmap, hX]
    congr 1
    · by_cases h : i = 0
      · simp only [h, ↓reduceIte]
        rw [hX]
      · simp [h]
    · refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : idx l.1 = i
      · simp only [h, ↓reduceIte]
        rw [hCX]
      · simp [h]
  rw [hcoeff_eq, TauCeti.NovikovSeries.single_add, TauCeti.NovikovSeries.single_add,
    hsingle_C]
  congr 1
  · by_cases h : i = 0
    · simp [h]
    · simp [h, TauCeti.NovikovSeries.single_zero]
  · rw [hsingle_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : idx l.1 = i
    · simp only [h, ↓reduceIte]
      exact hsingle_CX _ _
    · simp [h, TauCeti.NovikovSeries.single_zero]

/-- The restricted Euler class expands in the quantum Poincaré basis with the origin
polynomials `tPoly`. -/
theorem restrictedEulerClass_originExpansion
    (Y : SmoothProjectiveComplexVariety)
    (ample : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (sH m : ℕ)
    (φH : Module.Basis (Fin (sH + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (sH + 1) → ℕ)
    (hunit : (φH 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (kH : {i : Fin (sH + 1) // m < i.val} → ℕ)
    (hkH : ∀ i, 2 ≤ kH i ∧ deg i.1 = 2 * kH i)
    (idx : Fin (sH + 1) ↪ Fin (L + 1)) (hidx0 : idx 0 = 0)
    (hbasis : ∀ i, complexPointULiftToBetti Y.over (φH i).val =
      (quantumPoincareBasis Y φ).1 (idx i)) :
    let n := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension n Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let b := (quantumPoincareBasis Y φ).1
    let T := TopCat.of (ComplexPoint Y.over)
    let HC := fun n : ℕ => ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T))
    let V := Option {i : Fin (sH + 1) // m < i.val}
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap ample)
    let c1X := DirectSum.of (fun r : ℕ => Singular.Cohomology ℂ T r) 2
      (complexifiedTangentChernClass Y)
    let coeffToSeries : MvPolynomial V ℂ →ₗ[ℂ] MvPowerSeries V ℂ :=
      (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ)).toLinearMap
    let tPoly : Fin (L + 1) → MvPolynomial V ℂ := fun i =>
      MvPolynomial.C (b.repr c1X i) +
        (if i = 0 then MvPolynomial.X (none : V) else 0) +
        ∑ l : {i : Fin (sH + 1) // m < i.val},
          if idx l.1 = i then
            MvPolynomial.C ((1 : ℂ) - (deg l.1 : ℂ) / 2) * MvPolynomial.X (some l)
          else 0
    restrictedEulerClass Y ample sH m φH deg =
      ∑ i : Fin (L + 1), b i ⊗ₜ[ℂ]
        (TauCeti.NovikovSeries.single 0 (coeffToSeries (tPoly i))) := by
  classical
  intro n b T HC V Cbar c1X coeffToSeries tPoly
  have hCmap : ∀ a : ℂ, coeffToSeries (MvPolynomial.C a) = MvPowerSeries.C a := by
    intro a
    change (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ))
      (MvPolynomial.C a) = MvPowerSeries.C a
    rw [MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.coe_C]
    rw [MvPowerSeries.map_C, Algebra.algebraMap_self_apply]
  have hsingle_C (a : ℂ) :
      (TauCeti.NovikovSeries.single 0 (MvPowerSeries.C a) : Cbar) =
        algebraMap ℂ Cbar a := by
    rw [TauCeti.NovikovSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self_apply]
  have hc1 : complexPointULiftToBetti Y.over
      (DirectSum.of HC 2 (actualTangentFirstChernClassTC Y n)) = c1X := by
    have h := complexPointULiftToBetti_of Y.over (d := 2)
      (actualTangentFirstChernClassTC Y n)
    change complexPointULiftToBetti Y.over
      (DirectSum.of (fun r : ℕ => ↥((TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj
          (Opposite.op (TopCat.of (ComplexPoint Y.over))))) 2
        (actualTangentFirstChernClassTC Y n)) = c1X
    rw [h]
    change DirectSum.of (fun r : ℕ => Singular.Cohomology ℂ
        (TopCat.of (ComplexPoint Y.over)) r) 2
        (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).toLinearEquiv.trans
          (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 2))
            (actualTangentFirstChernClassTC Y n)) =
      DirectSum.of (fun r : ℕ => Singular.Cohomology ℂ
        (TopCat.of (ComplexPoint Y.over)) r) 2 (complexifiedTangentChernClass Y)
    rw [tangentChernClass_comparison Y]
  have hE : restrictedEulerClass Y ample sH m φH deg =
      c1X ⊗ₜ[ℂ] (1 : Cbar) +
        b 0 ⊗ₜ[ℂ]
          (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (none : V)) : Cbar) +
        ∑ l : {i : Fin (sH + 1) // m < i.val},
          b (idx l.1) ⊗ₜ[ℂ]
            (((1 : ℂ) - (deg l.1 : ℂ) / 2) •
              (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some l)) : Cbar)) := by
    rw [restrictedEulerClass_eq_coefficient_form Y ample sH m φH deg hunit kH hkH]
    dsimp only
    rw [hc1]
    have h0 : complexPointULiftToBetti Y.over (φH 0).val = b 0 := by
      rw [hbasis 0, hidx0]
    have hH : ∀ l : {i : Fin (sH + 1) // m < i.val},
        complexPointULiftToBetti Y.over (φH l.1).val = b (idx l.1) := fun l => hbasis l.1
    simp only [h0, hH]
    have hscalar (l : {i : Fin (sH + 1) // m < i.val}) :
        (((1 : ℤ) - (kH l : ℤ)) •
          (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some l)) : Cbar)) =
        (((1 : ℂ) - (deg l.1 : ℂ) / 2) •
          (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some l)) : Cbar)) := by
      rw [← Int.cast_smul_eq_zsmul ℂ]
      congr 1
      rw [(hkH l).2]
      push_cast
      ring
    simp_rw [hscalar]
  have hseries_tPoly (i : Fin (L + 1)) :
      (TauCeti.NovikovSeries.single 0 (coeffToSeries (tPoly i)) : Cbar) =
        algebraMap ℂ Cbar (b.repr c1X i) +
          (if i = 0 then
            (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (none : V)) : Cbar)
           else 0) +
          ∑ l : {i : Fin (sH + 1) // m < i.val},
            if idx l.1 = i then
              (((1 : ℂ) - (deg l.1 : ℂ) / 2) •
                (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some l)) : Cbar))
            else 0 :=
    tPolySeriesExpansion Y ample L φ sH m deg idx i
  have hc1_terms : c1X ⊗ₜ[ℂ] (1 : Cbar) =
      ∑ i : Fin (L + 1), b i ⊗ₜ[ℂ]
        (TauCeti.NovikovSeries.single 0
          (coeffToSeries (MvPolynomial.C (b.repr c1X i)))) := by
    conv_lhs =>
      rw [show c1X = ∑ i : Fin (L + 1), b.repr c1X i • b i from (b.sum_repr c1X).symm]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hCmap]
    rw [hsingle_C]
    rw [Algebra.algebraMap_eq_smul_one]
    have h := TensorProduct.smul_tmul_smul (R := ℂ) (r := (1 : ℂ))
      (s := b.repr c1X i) (m := b i) (n := (1 : Cbar))
    simpa only [one_mul, one_smul, T, TensorProduct.smul_tmul'] using h.symm
  have hRHS :
      (∑ i : Fin (L + 1), b i ⊗ₜ[ℂ]
        (TauCeti.NovikovSeries.single 0 (coeffToSeries (tPoly i)))) =
      (∑ i : Fin (L + 1), b i ⊗ₜ[ℂ]
        (TauCeti.NovikovSeries.single 0
          (coeffToSeries (MvPolynomial.C (b.repr c1X i))))) +
      b 0 ⊗ₜ[ℂ]
        (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (none : V)) : Cbar) +
      ∑ l : {i : Fin (sH + 1) // m < i.val},
        b (idx l.1) ⊗ₜ[ℂ]
          (((1 : ℂ) - (deg l.1 : ℂ) / 2) •
            (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some l)) : Cbar)) := by
    have hcoeff_term (i : Fin (L + 1)) :
        (TauCeti.NovikovSeries.single 0
          (coeffToSeries (MvPolynomial.C (b.repr c1X i))) : Cbar) =
          algebraMap ℂ Cbar (b.repr c1X i) := by
      rw [hCmap, hsingle_C]
    simp_rw [hseries_tPoly, hcoeff_term]
    have hsum_if :
        (∑ i : Fin (L + 1), b i ⊗ₜ[ℂ]
          (if i = 0 then
            (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (none : V)) : Cbar)
           else 0)) =
          b 0 ⊗ₜ[ℂ]
            (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (none : V)) : Cbar) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hsum_high :
        (∑ i : Fin (L + 1), ∑ l : {i : Fin (sH + 1) // m < i.val},
          b i ⊗ₜ[ℂ]
            (if idx l.1 = i then
              (((1 : ℂ) - (deg l.1 : ℂ) / 2) •
                (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some l)) : Cbar))
             else 0)) =
          ∑ l : {i : Fin (sH + 1) // m < i.val},
            b (idx l.1) ⊗ₜ[ℂ]
              (((1 : ℂ) - (deg l.1 : ℂ) / 2) •
                (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some l)) : Cbar)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single (idx l.1)]
      · simp
      · intro i _ hi
        have hne : idx l.1 ≠ i := fun h => hi h.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_sum,
      Finset.sum_add_distrib]
    rw [hsum_if, hsum_high]
  rw [hE]
  rw [hc1_terms]
  exact hRHS.symm

end HodgeAtoms
