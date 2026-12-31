module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product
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

open AlgebraicGeometry AlgebraicTopology CategoryTheory Opposite HodgeAtoms.Stack
open scoped DirectSum CategoryTheory TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Pairing vanishing for every complementary homogeneous test class forces the
restricted product of a homogeneous generator to have no low-degree component. -/
@[blueprint "graded_pairing_tensor_support"]
theorem gradedPairingTensorSupport
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 Y.structureMap]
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
    (d kα : ℕ) (hkα : kα = 1 ∨ kα = 2)
    (α : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) (2 * kα))
    (hpair : ∀ (γd : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) d)
        (t : ℕ) (ht : t < d + 2)
        (τ : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) (4 - t)),
        let V := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
        let αT : V := DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
          (2 * kα) α
        let R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A)
        let star := restrictedProduct Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
        let γT : V := DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γd
        let τT : V := DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) (4 - t) τ
        letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
        ((canonicalPoincarePairing Y).1.baseChange R)
          ((TensorProduct.comm ℂ R V).symm (star (αT ⊗ₜ[ℂ] (1 : R)) (γT ⊗ₜ[ℂ] (1 : R))))
          ((1 : R) ⊗ₜ[ℂ] τT) = 0)
    (γp : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) d) :
    let V := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
    let αT : V := DirectSum.lof ℂ ℕ
      (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) (2 * kα) α
    let R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let star := restrictedProduct Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
    star (αT ⊗ₜ[ℂ] (1 : R))
      ((DirectSum.lof ℂ ℕ
        (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γp) ⊗ₜ[ℂ] (1 : R)) ∈
      Submodule.span R
        {x : V ⊗[ℂ] R | ∃ (ξ : V) (w : R),
          (∀ (t : ℕ), t < d + 2 →
            DirectSum.component ℂ ℕ
              (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) t ξ = 0) ∧
          x = ξ ⊗ₜ[ℂ] w} := by
  intro V αT R star
  let _ : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
  let H : ℕ → Type := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
  let z : V ⊗[ℂ] R := star (αT ⊗ₜ[ℂ] (1 : R))
    ((DirectSum.lof ℂ ℕ H d γp) ⊗ₜ[ℂ] (1 : R))
  let B : LinearMap.BilinForm ℂ V := (canonicalPoincarePairing Y).1
  let Ndim : ℕ := TopologicalSpace.dim Y.over.left
  have hNdim : Ndim = 2 := SmoothOfRelativeDimension.dim_eq (f := Y.structureMap) 2
  let _ : SmoothOfRelativeDimension Ndim Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  have hB : B = (poincare_pairing Ndim Y.over).choose := rfl
  obtain ⟨_, _, hzero, _, hsepL, _, _, _⟩ := (poincare_pairing Ndim Y.over).choose_spec
  have hBzero : ∀ (p q : ℕ) (x : H p) (y : H q), p + q ≠ 4 →
      B (DirectSum.of H p x) (DirectSum.of H q y) = 0 := by
    intro p q x y hpq
    rw [hB]
    exact hzero p q x y (by omega)
  have hBsep : ∀ v : V, (∀ w : V, B v w = 0) → v = 0 := by
    intro v hv
    rw [hB] at hv
    exact hsepL v hv
  have hB_of_vanish : ∀ (t : ℕ) (x : H t),
      (∀ (q : ℕ) (y : H q), B (DirectSum.of H t x) (DirectSum.of H q y) = 0) → x = 0 := by
    intro t x hx
    have hof : DirectSum.of H t x = 0 := by
      apply hBsep
      intro w
      refine DirectSum.induction_on w ?_ ?_ ?_
      · simp
      · intro q y
        exact hx q y
      · intro w₁ w₂ h₁ h₂
        simp [map_add, h₁, h₂]
    have h0 := congr_arg (fun v : V => v t) hof
    simpa [DirectSum.of_eq_same] using h0
  have hB_proj : ∀ (v : V) (t : ℕ) (ht : t ≤ 4) (τ : H (4 - t)),
      B v (DirectSum.of H (4 - t) τ) = B (DirectSum.of H t (v t)) (DirectSum.of H (4 - t) τ) := by
    intro v t ht τ
    refine DirectSum.induction_on v ?_ ?_ ?_
    · simp
    · intro p x
      by_cases hpt : p = t
      · subst hpt
        rw [DirectSum.of_eq_same]
      · have hzeroL : B (DirectSum.of H p x) (DirectSum.of H (4 - t) τ) = 0 :=
          hBzero p (4 - t) x τ (by omega)
        have hzeroR : (DirectSum.of H p x) t = 0 :=
          DirectSum.of_eq_of_ne (β := H) p t x (Ne.symm hpt)
        change B (DirectSum.of H p x) (DirectSum.of H (4 - t) τ) =
          B (DirectSum.of H t ((DirectSum.of H p x) t)) (DirectSum.of H (4 - t) τ)
        rw [hzeroL, hzeroR, map_zero, map_zero, LinearMap.zero_apply]
    · intro v₁ v₂ h₁ h₂
      simp [map_add, h₁, h₂]
  have hcomp_eq_zero : ∀ (v : V) (t : ℕ),
      (∀ τ : H (4 - t), B v (DirectSum.of H (4 - t) τ) = 0) → v t = 0 := by
    intro v t hv
    apply hB_of_vanish t (v t)
    intro q y
    by_cases ht : t ≤ 4
    · by_cases hq : q = 4 - t
      · subst hq
        rw [← hB_proj v t ht y]
        exact hv y
      · exact hBzero t q (v t) y (by omega)
    · exact hBzero t q (v t) y (by omega)
  have habstract : ∀ (R' : Type) [CommRing R'] [Algebra ℂ R'] (z' : V ⊗[ℂ] R'),
      (∀ (t : ℕ), t < d + 2 → ∀ (τ : H (4 - t)),
        (B.baseChange R') ((TensorProduct.comm ℂ R' V).symm z')
          ((1 : R') ⊗ₜ[ℂ] (DirectSum.of H (4 - t) τ)) = 0) →
      let _ : Module R' (V ⊗[ℂ] R') := (TensorProduct.comm ℂ R' V).symm.toAddEquiv.module R'
      z' ∈ Submodule.span R'
        {x : V ⊗[ℂ] R' | ∃ (ξ : V) (w : R'),
          (∀ (t : ℕ), t < d + 2 → DirectSum.component ℂ ℕ H t ξ = 0) ∧
          x = ξ ⊗ₜ[ℂ] w} := by
    classical
    intro R' _ _ z' hz'
    let _ : Module R' (V ⊗[ℂ] R') := (TensorProduct.comm ℂ R' V).symm.toAddEquiv.module R'
    let bR := Module.Basis.ofVectorSpace ℂ R'
    let coordV : Module.Basis.ofVectorSpaceIndex ℂ R' → (V ⊗[ℂ] R' →ₗ[ℂ] V) := fun i =>
      (TensorProduct.rid ℂ V).toLinearMap.comp (LinearMap.lTensor V (bR.coord i))
    have hcoordV_tmul : ∀ i (v : V) (r : R'), coordV i (v ⊗ₜ[ℂ] r) = (bR.repr r i) • v := by
      intro i v r
      change (TensorProduct.rid ℂ V) (v ⊗ₜ[ℂ] (bR.coord i r)) = (bR.repr r i) • v
      simp [Module.Basis.coord_apply]
    have hdecomp : ∀ w : V ⊗[ℂ] R',
        ∃ s : Finset (Module.Basis.ofVectorSpaceIndex ℂ R'),
          (∀ i, i ∉ s → coordV i w = 0) ∧ w = ∑ i ∈ s, (coordV i w) ⊗ₜ[ℂ] bR i := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul v r =>
        refine ⟨(bR.repr r).support, ?_, ?_⟩
        · intro i hi
          rw [hcoordV_tmul]
          have h0 : bR.repr r i = 0 := Finsupp.notMem_support_iff.mp hi
          simp [h0]
        · have hr : ∑ i ∈ (bR.repr r).support, (bR.repr r i) • bR i = r := by
            calc
              ∑ i ∈ (bR.repr r).support, (bR.repr r i) • bR i
                  = Finsupp.linearCombination ℂ bR (bR.repr r) := by
                    rw [Finsupp.linearCombination_apply, Finsupp.sum]
              _ = r := bR.linearCombination_repr r
          calc
            v ⊗ₜ[ℂ] r = v ⊗ₜ[ℂ] (∑ i ∈ (bR.repr r).support, (bR.repr r i) • bR i) := by
              rw [hr]
            _ = ∑ i ∈ (bR.repr r).support, v ⊗ₜ[ℂ] ((bR.repr r i) • bR i) := by
              rw [TensorProduct.tmul_sum]
            _ = ∑ i ∈ (bR.repr r).support, ((bR.repr r i) • v) ⊗ₜ[ℂ] bR i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [TensorProduct.smul_tmul]
            _ = ∑ i ∈ (bR.repr r).support, (coordV i (v ⊗ₜ[ℂ] r)) ⊗ₜ[ℂ] bR i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hcoordV_tmul]
      | add w₁ w₂ h₁ h₂ =>
        rcases h₁ with ⟨s₁, h10, h1eq⟩
        rcases h₂ with ⟨s₂, h20, h2eq⟩
        refine ⟨s₁ ∪ s₂, ?_, ?_⟩
        · intro i hi
          have hi1 : i ∉ s₁ := fun h => hi (Finset.mem_union_left s₂ h)
          have hi2 : i ∉ s₂ := fun h => hi (Finset.mem_union_right s₁ h)
          rw [map_add, h10 i hi1, h20 i hi2, add_zero]
        · have hsum1 : ∑ i ∈ s₁ ∪ s₂, (coordV i w₁) ⊗ₜ[ℂ] bR i =
              ∑ i ∈ s₁, (coordV i w₁) ⊗ₜ[ℂ] bR i := by
            symm
            refine Finset.sum_subset Finset.subset_union_left ?_
            intro i _ hi
            rw [h10 i hi, TensorProduct.zero_tmul]
          have hsum2 : ∑ i ∈ s₁ ∪ s₂, (coordV i w₂) ⊗ₜ[ℂ] bR i =
              ∑ i ∈ s₂, (coordV i w₂) ⊗ₜ[ℂ] bR i := by
            symm
            refine Finset.sum_subset Finset.subset_union_right ?_
            intro i _ hi
            rw [h20 i hi, TensorProduct.zero_tmul]
          calc
            w₁ + w₂ = (∑ i ∈ s₁, (coordV i w₁) ⊗ₜ[ℂ] bR i) +
                (∑ i ∈ s₂, (coordV i w₂) ⊗ₜ[ℂ] bR i) := by rw [← h1eq, ← h2eq]
            _ = (∑ i ∈ s₁ ∪ s₂, (coordV i w₁) ⊗ₜ[ℂ] bR i) +
                (∑ i ∈ s₁ ∪ s₂, (coordV i w₂) ⊗ₜ[ℂ] bR i) := by rw [hsum1, hsum2]
            _ = ∑ i ∈ s₁ ∪ s₂, ((coordV i w₁) ⊗ₜ[ℂ] bR i + (coordV i w₂) ⊗ₜ[ℂ] bR i) := by
              rw [Finset.sum_add_distrib]
            _ = ∑ i ∈ s₁ ∪ s₂, (coordV i (w₁ + w₂)) ⊗ₜ[ℂ] bR i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_add, TensorProduct.add_tmul]
    have hcoord_pair : ∀ (i : Module.Basis.ofVectorSpaceIndex ℂ R') (w : V ⊗[ℂ] R') (u : V),
        bR.coord i ((B.baseChange R') ((TensorProduct.comm ℂ R' V).symm w) ((1 : R') ⊗ₜ[ℂ] u)) =
          B (coordV i w) u := by
      intro i w u
      induction w using TensorProduct.inductionOn with
      | tmul v r =>
        rw [hcoordV_tmul]
        change bR.coord i ((B.baseChange R') (r ⊗ₜ[ℂ] v) ((1 : R') ⊗ₜ[ℂ] u)) =
          B ((bR.repr r i) • v) u
        rw [LinearMap.BilinForm.baseChange_tmul, mul_one, map_smul, Module.Basis.coord_apply,
          smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
      | add w₁ w₂ h₁ h₂ =>
        rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply,
          h₁, h₂]
    rcases hdecomp z' with ⟨s0, _, hz'eq⟩
    rw [hz'eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Submodule.subset_span ?_
    refine ⟨coordV i z', bR i, ?_, rfl⟩
    intro t ht
    change (coordV i z') t = 0
    apply hcomp_eq_zero (coordV i z') t
    intro τ
    rw [← hcoord_pair i z' (DirectSum.of H (4 - t) τ), hz' t ht τ, map_zero]
  exact habstract R z fun t ht τ => by
    have hp := hpair γp t ht τ
    exact hp

end HodgeAtoms
