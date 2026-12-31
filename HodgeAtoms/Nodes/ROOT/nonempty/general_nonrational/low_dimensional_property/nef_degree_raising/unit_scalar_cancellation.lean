module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.dual_product_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_series_constr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation_bulk_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation_curve_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation_zero_coeff
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Unit scalar cancellation for the restricted quantum product on a smooth
connected projective surface `S` over `C`: the unit coordinate `u` times the
degree-zero unit class is the `⋆_x` unit, so `(u·1) ⋆_x γ = u·γ` for every
`γ ∈ H^*(S;C) ⊗_C Ĉ_S`. The product `⋆_x` is the restricted product of
`restricted_product`, here stated for a surface (`dim S = 2`). The proof uses
the unit axiom (forgetting) and the degree-zero value. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation"]
theorem unitScalarCancellation
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme)
    (hA : IsAmple S.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces S).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree S p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients S.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of S.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of S.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n)) :
    let V := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n
    let R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses S.structureMap))
      (energyOnEffectiveNumericalClasses S.structureMap A)
    let u : R := TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none)
    let unit : V := DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n)
      0 (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint S.over)))
    let star := restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
    ∀ γ : V ⊗[ℂ] R, star (u • (unit ⊗ₜ[ℂ] (1 : R))) γ = u • γ := by
  intro V R u unit star γ
  letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
  have hlin : star (u • (unit ⊗ₜ[ℂ] (1 : R))) γ =
      u • star (unit ⊗ₜ[ℂ] (1 : R)) γ := by
    exact congrArg (fun f => f γ) (star.map_smul u (unit ⊗ₜ[ℂ] (1 : R)))
  have hid : ∀ γ' : V ⊗[ℂ] R, star (unit ⊗ₜ[ℂ] (1 : R)) γ' = γ' := by
    have hstar : star = restrictedFiniteDualProduct e (canonicalPoincarePairing S).1
        (canonicalPoincarePairing S).2
        (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun c =>
          restrictedCorrelatorSeries S A hA s m φ (e a) (e b) (e c))))) := rfl
    let flip : (R ⊗[ℂ] V) ≃ₗ[R] (V ⊗[ℂ] R) :=
      (TensorProduct.comm ℂ R V).symm.toAddEquiv.linearEquiv R |>.symm
    let eNative : Module.Basis (Fin (L + 1)) R (V ⊗[ℂ] R) := (e.baseChange R).map flip
    have hnative : ∀ i : Fin (L + 1), eNative i = e i ⊗ₜ[ℂ] (1 : R) := by
      intro i
      change flip ((e.baseChange R) i) = _
      rw [Module.Basis.baseChange_apply]
      change (TensorProduct.comm ℂ R V) ((1 : R) ⊗ₜ[ℂ] e i) = _
      exact TensorProduct.comm_tmul (R := ℂ) (M := R) (N := V) (1 : R) (e i)
    intro γ'
    have hbasis : ∀ j : Fin (L + 1),
        star (unit ⊗ₜ[ℂ] (1 : R)) (e j ⊗ₜ[ℂ] (1 : R)) = e j ⊗ₜ[ℂ] (1 : R) := by
      intro j
      have hD : ∀ v w : V,
          restrictedCorrelatorSeries S A hA s m φ unit v w =
            TauCeti.NovikovSeries.single 0
              (MvPowerSeries.C ((canonicalPoincarePairing S).1 v w)) := by
        intro v w
        apply TauCeti.NovikovSeries.ext
        intro d
        apply MvPowerSeries.ext
        intro ex
        have hL : MvPowerSeries.coeff ex
            ((restrictedCorrelatorSeries S A hA s m φ unit v w).coeff d) =
            restrictedProductCoefficient S s m
              (fun j => complexBettiToTauCeti (TopCat.of (ComplexPoint S.over))
                (restrictedBulkInsertion S s φ j))
              d (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over)) unit)
              (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over)) v)
              (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over)) w) ex := rfl
        rw [hL, TauCeti.NovikovSeries.coeff_single]
        by_cases hd : d = 0
        · by_cases hex : ex = 0
          · subst hd
            subst hex
            rw [unitScalarCancellation_zero_coeff S s m φ v w]
            simp
          · subst hd
            rw [unitScalarCancellation_bulk_coeff S s m φ 0 v w ex hex]
            simp [hex, MvPowerSeries.coeff_C]
        · by_cases hex : ex = 0
          · subst hex
            rw [unitScalarCancellation_curve_coeff S s m φ d hd v w]
            simp [Pi.single_eq_of_ne hd]
          · rw [unitScalarCancellation_bulk_coeff S s m φ d v w ex hex]
            simp [Pi.single_eq_of_ne hd]
      have hC : ∀ v w z : V,
          (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun c =>
            restrictedCorrelatorSeries S A hA s m φ (e a) (e b) (e c))))) v w z =
            restrictedCorrelatorSeries S A hA s m φ v w z := by
        intro v w z
        refine restrictedCorrelatorSeries_eq_of_basis S A hA s m φ L e _ ?_ v w z
        intro a b k
        simp
      rw [hstar]
      apply eNative.repr.injective
      ext k : 1
      have hf : ∀ l : Fin (L + 1),
          (canonicalPoincarePairing S).1 (e l)
            (((canonicalPoincarePairing S).1.flip.dualBasis
              (canonicalPoincarePairing S).2.flip e) k) =
            if l = k then 1 else 0 := by
        intro l
        have h := LinearMap.BilinForm.apply_dualBasis_left
          (canonicalPoincarePairing S).2.flip e k l
        rw [LinearMap.BilinForm.flip_apply] at h
        exact h
      have hrep := restrictedFiniteDualProduct_repr_tmul e (canonicalPoincarePairing S).1
        (canonicalPoincarePairing S).2
        (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun c =>
          restrictedCorrelatorSeries S A hA s m φ (e a) (e b) (e c)))))
        j k (((canonicalPoincarePairing S).1.flip.dualBasis
          (canonicalPoincarePairing S).2.flip e) k) hf unit (1 : R)
      have hrep2 : eNative.repr (e j ⊗ₜ[ℂ] (1 : R)) k =
          if j = k then (1 : R) else 0 := by
        rw [← hnative j, Module.Basis.repr_self, Finsupp.single_apply]
      have hcEq : (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun c =>
            restrictedCorrelatorSeries S A hA s m φ (e a) (e b) (e c)))))
            unit (e j)
            (((canonicalPoincarePairing S).1.flip.dualBasis
              (canonicalPoincarePairing S).2.flip e) k) =
          TauCeti.NovikovSeries.single 0
            (MvPowerSeries.C ((canonicalPoincarePairing S).1 (e j)
              (((canonicalPoincarePairing S).1.flip.dualBasis
                (canonicalPoincarePairing S).2.flip e) k))) := by
        rw [hC unit (e j) _, hD (e j) _]
      have hsingle : (1 : R) *
            (TauCeti.NovikovSeries.single 0
              (MvPowerSeries.C ((canonicalPoincarePairing S).1 (e j)
                (((canonicalPoincarePairing S).1.flip.dualBasis
                  (canonicalPoincarePairing S).2.flip e) k)))) =
          if j = k then (1 : R) else 0 := by
        rw [hf j]
        by_cases hkj : j = k
        · subst hkj
          simp
        · simp [hkj]
      exact hrep.trans ((congrArg (fun x => (1 : R) * x) hcEq).trans
        (hsingle.trans hrep2.symm))
    have h1 : γ' = ∑ i, (eNative.repr γ' i) • eNative i := (eNative.sum_repr γ').symm
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hnative i, hbasis i]
  rw [hlin, hid]

end HodgeAtoms
