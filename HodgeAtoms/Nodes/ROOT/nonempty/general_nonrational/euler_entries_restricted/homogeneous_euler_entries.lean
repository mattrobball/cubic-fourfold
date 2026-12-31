module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.dual_product_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.euler_class_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.pairing_and_trilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.restricted_series_weighted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.weighted_novikov
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_series_constr
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.Order.Separable
import TauCeti.Topology.Algebra.ConstMulAction

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/- In any homogeneous basis of full singular cohomology, each matrix coefficient of the restricted
   quantum Euler operator has weight equal to the source degree plus two minus the target degree.
   The operator is constructed using the specified homogeneous basis of the algebraic Hodge space. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries"]
theorem homogeneousEulerEntries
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
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (cohomDegree : Fin (L + 1) → ℕ)
    (hcoh : ∀ i, ∃ x : Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint Y.over)) (cohomDegree i),
      e i = DirectSum.of _ (cohomDegree i) x) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := by
      change IsProper Y.structureMap
      exact IsProjective.isProper (f := Y.structureMap)
    letI : SmoothOfRelativeDimension d (Y.over.left ↘ Spec (.of ℂ)) := by
      change SmoothOfRelativeDimension d Y.structureMap
      infer_instance
    let k : {i : Fin (s + 1) // m < i.val} → ℕ := fun i => Classical.choose (hdeg i.val i.property)
    let hk : ∀ i, 2 ≤ k i := fun i => (Classical.choose_spec (hdeg i.val i.property)).1
    let X := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
    let I := Option {i : Fin (s + 1) // m < i.val}
    let M := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energy := energyOnEffectiveNumericalClasses Y.structureMap A
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries I ℂ) M energy
    let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    letI : Module Cbar
        (X ⊗[ℂ] Cbar) :=
      (TensorProduct.comm ℂ Cbar
        X).symm.toAddEquiv.module Cbar
    let eC : Module.Basis (Fin (L + 1)) Cbar (Cbar ⊗[ℂ] X) := e.baseChange Cbar
    let flip : (Cbar ⊗[ℂ] X) ≃ₗ[Cbar] (X ⊗[ℂ] Cbar) :=
      (TensorProduct.comm ℂ Cbar X).symm.toAddEquiv.linearEquiv Cbar |>.symm
    let eR : Module.Basis (Fin (L + 1)) Cbar (X ⊗[ℂ] Cbar) := eC.map flip
    ∀ i j, let q := (eR.repr (κ (e i ⊗ₜ[ℂ] (1 : Cbar)))) j
      q ∈ (coefficientRings (F := ℂ) Y.over.left d A hA ℂ m s hms k hk).finiteHomogeneous ∧
      ∀ β ex, (q.coeff β) ex ≠ 0 →
        2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β +
          2 * (ex none : ℤ) +
          ∑ r : {i : Fin (s + 1) // m < i.val},
            (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ) =
          (cohomDegree i : ℤ) + 2 - cohomDegree j := by
  intro d k hk X I M energy Cbar κ eC flip eR i j q
  let instM : Module Cbar (X ⊗[ℂ] Cbar) :=
    (TensorProduct.comm ℂ Cbar X).symm.toAddEquiv.module Cbar
  let : SmoothOfRelativeDimension d Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
  let : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
  let : Smooth (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth Y.structureMap)
  let : SmoothOfRelativeDimension d (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension d Y.structureMap)
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  have hkdeg : ∀ r, deg r.1 = 2 * k r := fun r => (Classical.choose_spec (hdeg r.1 r.2)).2
  have hψ : ∀ j, ∃ x, complexBettiToTauCeti T (restrictedBulkInsertion Y s φ j) = DirectSum.of
      (fun r => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg j) x := by
    intro j
    obtain ⟨p, a, hp, hval⟩ := hφ j
    rw [hp]
    let c := (complexCoefficients Y.analyticPoint (2 * p)).1.1 a
    let c' := ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (2 * p)).toLinearEquiv.trans
      (complexBettiCompare T (2 * p))) c
    have hU : complexPointULiftToBetti Y.over (φ j).val = DirectSum.of _ (2 * p) c' := by
      rw [hval]
      change DirectSum.congrLinearEquiv _ _ = _
      rw [DirectSum.coe_congrLinearEquiv]
      exact DirectSum.lmap_of _ _ _
    refine ⟨(complexBettiCompare T (2 * p)).symm c', ?_⟩
    change complexBettiToTauCeti T (complexPointULiftToBetti Y.over (φ j).val) = _
    rw [hU]
    change DirectSum.congrLinearEquiv _ _ = _
    rw [DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_of _ _ _
  obtain ⟨c₁, o, w, hE⟩ := restrictedEulerClass_homogeneous_decomposition Y A s m φ deg
    (fun j => by
      obtain ⟨p, a, hp, hval⟩ := hφ j
      rw [hp]
      exact ⟨(complexCoefficients Y.analyticPoint (2 * p)).1.1 a, hval⟩)
  obtain ⟨hle, f₀, hf⟩ := canonicalPoincarePairing_right_dual Y L e cohomDegree hcoh j
  obtain ⟨xi, hxi⟩ := hcoh i
  let f : X := DirectSum.of _ _ f₀
  let S := restrictedCorrelatorSeries Y A hA s m φ
  let C := e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun c =>
    S (e a) (e b) (e c))))
  let P := restrictedFiniteDualProduct (R := Cbar) e (canonicalPoincarePairing Y).1
    (canonicalPoincarePairing Y).2 C
  have hG : ∀ (x : X) (r : Cbar),
      eR.repr (P (x ⊗ₜ[ℂ] r) (e i ⊗ₜ[ℂ] (1 : Cbar))) j = r * S x (e i) f := by
    intro x r
    have h := restrictedFiniteDualProduct_repr_tmul (R := Cbar) e (canonicalPoincarePairing Y).1
      (canonicalPoincarePairing Y).2 C i j f hf x r
    rw [show C x (e i) f = S x (e i) f from
      restrictedCorrelatorSeries_eq_of_basis Y A hA s m φ L e C
        (fun a b k => by simp only [C, S, Module.Basis.constr_basis])
        x (e i) f] at h
    exact h
  let G : (X ⊗[ℂ] Cbar) →+ Cbar :=
    { toFun := fun z => eR.repr (P z (e i ⊗ₜ[ℂ] (1 : Cbar))) j
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hG' : ∀ (x : X) (r : Cbar), G (x ⊗ₜ[ℂ] r) = r * S x (e i) f := hG
  let t : Option {i : Fin (s + 1) // m < i.val} → Cbar := fun v =>
    TauCeti.NovikovSeries.single 0 (MvPowerSeries.X v)
  have hform : q = 1 * S (DirectSum.of _ 2 c₁) (e i) f + t none * S (DirectSum.of _ 0 o) (e i) f +
      ∑ r : {i : Fin (s + 1) // m < i.val}, (((1 : ℂ) - (deg r.1 : ℂ) / 2) • t (some r)) *
        S (DirectSum.of _ (deg r.1) (w r)) (e i) f := by
    have hq : q = G (restrictedEulerClass Y A s m φ deg) := rfl
    rw [hq, hE, map_add, map_add, map_sum]
    simp only [hG']
    rfl
  let rng := (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial I ℂ →+* MvPowerSeries I ℂ).range
  let qd : M → ℤ := fun β => 2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β
  let wt : I → ℤ := fun v => v.elim 2 (fun r => 2 - 2 * (k r : ℤ))
  let w0 : ℤ := (cohomDegree i : ℤ) + 2 - cohomDegree j
  let Good : Cbar → ℤ → Prop := fun a W => (∀ β, a.coeff β ∈ rng) ∧
    ∀ β (ex : I →₀ ℕ), MvPowerSeries.coeff ex (a.coeff β) ≠ 0 →
      qd β + ∑ u, wt u * (ex u : ℤ) = W
  have hsumwt : ∀ ex : I →₀ ℕ, ∑ u, wt u * (ex u : ℤ) =
      2 * (ex none : ℤ) + ∑ r, (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ) := by
    intro ex
    rw [Fintype.sum_option]
    rfl
  have hS : ∀ (a : ℕ) (x : Singular.Cohomology ℂ T a),
      Good (S (DirectSum.of _ a x) (e i) f) ((a : ℤ) + cohomDegree i - cohomDegree j) := by
    intro a x
    have hw := restrictedCorrelatorSeries_weighted Y d A hA s m hms φ deg hψ hdeg k hkdeg
      a (cohomDegree i) (2 * d - cohomDegree j) x xi f₀
    dsimp only at hw
    rw [← hxi] at hw
    refine ⟨hw.1, fun β ex hne => ?_⟩
    have h := hw.2 β ex hne
    have hcast : ((2 * d - cohomDegree j : ℕ) : ℤ) = 2 * (d : ℤ) - cohomDegree j := by
      have hle' : cohomDegree j ≤ 2 * d := hle
      omega
    rw [hcast] at h
    rw [hsumwt]
    change 2 * _ + _ = _
    linarith
  have hadd : ∀ {a b : Cbar} {W : ℤ}, Good a W → Good b W → Good (a + b) W := by
    intro a b W ha hb
    refine ⟨fun β => ?_, fun β ex hne => ?_⟩
    · rw [TauCeti.NovikovSeries.coeff_add]
      exact Subring.add_mem _ (ha.1 β) (hb.1 β)
    · rw [TauCeti.NovikovSeries.coeff_add, map_add] at hne
      by_cases h : MvPowerSeries.coeff ex (a.coeff β) = 0
      · rw [h, zero_add] at hne
        exact hb.2 β ex hne
      · exact ha.2 β ex h
  have hzero : ∀ W : ℤ, Good 0 W := by
    intro W
    refine ⟨fun β => ?_, fun β ex hne => ?_⟩
    · rw [TauCeti.NovikovSeries.coeff_zero]
      exact Subring.zero_mem _
    · rw [TauCeti.NovikovSeries.coeff_zero, map_zero] at hne
      exact absurd rfl hne
  have hsm : ∀ (c : ℂ) (v : I), c • t v =
      TauCeti.NovikovSeries.single 0 (MvPowerSeries.monomial (Finsupp.single v 1) c) := by
    intro c v
    apply TauCeti.NovikovSeries.ext
    intro β
    rw [TauCeti.NovikovSeries.coeff_smul]
    by_cases hβ : β = 0
    · subst hβ
      simp only [t, TauCeti.NovikovSeries.coeff_single_same]
      rw [MvPowerSeries.X, ← map_smul, smul_eq_mul, mul_one]
    · simp only [t, TauCeti.NovikovSeries.coeff_single_of_ne hβ, smul_zero]
  have hmul : ∀ (a : Cbar) (W : ℤ) (c : ℂ) (v : I), Good a W →
      Good ((c • t v) * a) (W + wt v) := by
    intro a W c v ha
    rw [hsm]
    exact weighted_single_monomial_mul qd wt a W c v ha.1 ha.2
  have hT1 : Good (1 * S (DirectSum.of _ 2 c₁) (e i) f) w0 := by
    rw [one_mul]
    have h := hS 2 c₁
    have hw0 : ((2 : ℕ) : ℤ) + cohomDegree i - cohomDegree j = w0 := by
      simp only [w0]
      push_cast
      ring
    rwa [hw0] at h
  have hT2 : Good (t none * S (DirectSum.of _ 0 o) (e i) f) w0 := by
    have h := hmul _ _ 1 none (hS 0 o)
    rw [one_smul] at h
    have hw0 : ((0 : ℕ) : ℤ) + cohomDegree i - cohomDegree j + wt none = w0 := by
      simp only [wt, w0, Option.elim_none]
      push_cast
      ring
    rwa [hw0] at h
  have hT3 : ∀ r : {i : Fin (s + 1) // m < i.val},
      Good ((((1 : ℂ) - (deg r.1 : ℂ) / 2) • t (some r)) *
        S (DirectSum.of _ (deg r.1) (w r)) (e i) f) w0 := by
    intro r
    have h := hmul _ _ ((1 : ℂ) - (deg r.1 : ℂ) / 2) (some r) (hS (deg r.1) (w r))
    have hw0 : ((deg r.1 : ℕ) : ℤ) + cohomDegree i - cohomDegree j + wt (some r) = w0 := by
      simp only [wt, w0, Option.elim_some, hkdeg r]
      push_cast
      ring
    rwa [hw0] at h
  have hq_good : Good q w0 := by
    rw [hform]
    exact hadd (hadd hT1 hT2)
      (Finset.sum_induction _ (fun a => Good a w0) (fun _ _ => hadd) (hzero w0)
        (fun r _ => hT3 r))
  refine ⟨?_, fun β ex hne => ?_⟩
  · let rings := coefficientRings (F := ℂ) Y.over.left d A hA ℂ m s hms k hk
    refine (rings.finiteHomogeneous_mem_iff q).mpr
      ⟨1, fun _ => q, fun _ => w0, fun _ => ⟨hq_good.1, ?_⟩, ?_⟩
    · intro β J hne
      change (2 : ℕ) • numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β + _ = w0
      rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option, nsmul_eq_mul]
      have h := hq_good.2 β J hne
      rw [hsumwt] at h
      have hcomm (v : I) (z : ℤ) : (J v : ℤ) * z = z * (J v : ℤ) := mul_comm _ _
      simpa only [qd, Nat.cast_ofNat, hcomm, add_assoc] using h
    · exact (Fin.sum_univ_one (fun _ : Fin 1 => q)).symm
  · have h := hq_good.2 β ex hne
    rw [hsumwt] at h
    change 2 * _ + _ = _ at h
    change _ = w0
    linarith

end HodgeAtoms
