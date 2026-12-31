module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.RingTheory.NovikovSeries.Grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.characteristic_coefficient_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.euler_operator_basis_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.scalar_matrix_entries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.scalars_mem_finite_homogeneous
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.IsGaloisGroup.Basic
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Topology.Order.Separable
public import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Topology.Algebra.ConstMulAction

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- With respect to any ℂ-basis of `A_Y` or `V_Y`, every matrix entry of the restriction of
    the restricted quantum Euler operator `κ_Y` to `A_Y ⊗_ℂ Ĉ_Y` or `V_Y ⊗_ℂ Ĉ_Y` lies in
    `R_Y`; consequently the coefficients of `f_Y` and `g_Y` lie in `R_Y`. In a cohomologically
    homogeneous basis, the entry giving the coefficient of a basis vector of degree `dJ l` in
    the image of a basis vector of degree `dJ j` is homogeneous of degree `dJ j + 2 - dJ l`,
    and the coefficient of `T^(n-i)` in a characteristic polynomial of degree `n` (in
    particular of `f_Y` or `g_Y`) is homogeneous of degree `2 * i`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_entries_restricted"]
theorem eulerEntriesRestricted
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
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :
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
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ T n
    let I := Option {i : Fin (s + 1) // m < i.val}
    let M := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energy := energyOnEffectiveNumericalClasses Y.structureMap A
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries I ℂ) M energy
    let RY : Subring Cbar :=
      (coefficientRings (F := ℂ) Y.over.left d A hA ℂ m s hms k hk).finiteHomogeneous
    let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let HC' : ℕ → Type := fun r =>
      ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
    let toX : (⨁ r : ℕ, HC' r) ≃ₗ[ℂ] X := complexPointULiftToBetti Y.over
    let curveDegree : M → ℤ := fun β =>
      2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β
    let variableDegree : (I →₀ ℕ) → ℤ := fun ex =>
      2 * (ex none : ℤ) +
        ∑ r : {i : Fin (s + 1) // m < i.val},
          (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ)
    let coeffGrade : ℤ → Submodule ℂ (MvPowerSeries I ℂ) := fun w =>
      ⨅ ex : {ex : I →₀ ℕ // variableDegree ex ≠ w}, LinearMap.ker (MvPowerSeries.coeff ex.val)
    let grade := TauCeti.NovikovSeries.gradeByCoeff energy coeffGrade curveDegree
    ∀ W : Submodule ℂ (⨁ r : ℕ, HC' r),
      (W = (hodgeClassSpaces Y).1.1 ∨ W = (hodgeClassSpaces Y).1.2) →
      ∀ (J : Type) [Fintype J] (b : Module.Basis J ℂ W) (N : Matrix J J Cbar),
        IsScalarExtensionMatrix (k := ℂ) κ (fun j => toX (b j : ⨁ r : ℕ, HC' r)) N →
        (∀ l j, N l j ∈ RY) ∧
        (∀ i : ℕ, i ≤ Fintype.card J → N.charpoly.coeff (Fintype.card J - i) ∈ RY) ∧
        ∀ (dJ : J → ℕ),
          (∀ j, ∃ x : HC' (dJ j), (b j : ⨁ r : ℕ, HC' r) = DirectSum.of _ (dJ j) x) →
          (∀ l j, N l j ∈ grade ((dJ j : ℤ) + 2 - dJ l)) ∧
          (∀ i : ℕ, i ≤ Fintype.card J →
            N.charpoly.coeff (Fintype.card J - i) ∈ grade (2 * (i : ℤ))) := by
  intro d k hk T X I M energy Cbar RY κ HC' toX curveDegree variableDegree coeffGrade grade
    W hW J _ b N hN
  have instProper : IsProper (Y.over.left ↘ Spec (.of ℂ)) := by
    change IsProper Y.structureMap
    exact IsProjective.isProper (f := Y.structureMap)
  have instSmooth : SmoothOfRelativeDimension d (Y.over.left ↘ Spec (.of ℂ)) := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap
    infer_instance
  have mem_grade (q : Cbar) (w : ℤ) : q ∈ grade w ↔
      ∀ β ex, q.coeff β ex ≠ 0 →
        2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β +
          2 * (ex none : ℤ) +
          ∑ r : {i : Fin (s + 1) // m < i.val},
            (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ) = w := by
    change q ∈ TauCeti.NovikovSeries.gradeByCoeff energy coeffGrade curveDegree w ↔ _
    rw [TauCeti.NovikovSeries.mem_gradeByCoeff]
    constructor
    · intro h β ex hne
      by_contra htotal
      have hvar : variableDegree ex ≠ w - curveDegree β := by
        intro h
        dsimp only [curveDegree, variableDegree] at h
        omega
      exact hne (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (h β) ⟨ex, hvar⟩))
    · intro h β
      apply (Submodule.mem_iInf _).mpr
      intro ex
      apply LinearMap.mem_ker.mpr
      by_contra hne
      apply ex.property
      have htotal := h β ex.val hne
      dsimp only [curveDegree, variableDegree]
      omega
  have hscal : ∀ a : ℂ, algebraMap ℂ Cbar a ∈ RY := by
    intro a
    let rings := coefficientRings (F := ℂ) Y.over.left d A hA ℂ m s hms k hk
    let curveDegree : M →+ ℤ :=
      (2 : ℕ) • numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d
    let variableWeight : I → ℤ := fun
      | none => 2
      | some i => 2 - 2 * (k i : ℤ)
    have hfinite := Classical.choose_spec
      (finite_homogeneous_subring M I ℂ energy curveDegree variableWeight)
    obtain ⟨n, b, z, hb, hsum⟩ := (hfinite.1 _).mp
      (algebraMap_mem_finiteHomogeneousSubring M I ℂ energy curveDegree variableWeight a)
    refine (rings.finiteHomogeneous_mem_iff _).mpr ⟨n, b, z, fun j => ⟨(hb j).1, ?_⟩, hsum⟩
    intro β J hne
    have h := (hb j).2 β J hne
    change (2 : ℕ) • numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β + _ =
      z j at h ⊢
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option] at h ⊢
    simpa only [variableWeight] using h
  have : Module.Finite ℂ X := Module.Finite.of_basis e
  have : Nontrivial X := ⟨⟨e 0, 0, e.ne_zero 0⟩⟩
  let instM : Module Cbar (X ⊗[ℂ] Cbar) :=
    (TensorProduct.comm ℂ Cbar X).symm.toAddEquiv.module Cbar
  let flip : (Cbar ⊗[ℂ] X) ≃ₗ[Cbar] (X ⊗[ℂ] Cbar) :=
    (TensorProduct.comm ℂ Cbar X).symm.toAddEquiv.linearEquiv Cbar |>.symm
  have key : ∀ (L' : ℕ) (e' : Module.Basis (Fin (L' + 1)) ℂ X) (deg' : Fin (L' + 1) → ℕ)
      (_ : ∀ i, ∃ x : Singular.Cohomology ℂ T (deg' i), e' i = DirectSum.of _ (deg' i) x)
      (i p : Fin (L' + 1)),
      ((e'.baseChange Cbar).map flip).repr (κ (e' i ⊗ₜ[ℂ] (1 : Cbar))) p ∈ RY ∧
      ∀ β ex, (((e'.baseChange Cbar).map flip).repr
          (κ (e' i ⊗ₜ[ℂ] (1 : Cbar))) p).coeff β ex ≠ 0 →
        2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) d β +
          2 * (ex none : ℤ) +
          ∑ r : {i : Fin (s + 1) // m < i.val},
            (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ) = (deg' i : ℤ) + 2 - deg' p := by
    intro L' e' deg' hcoh i p
    have hκ : restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L' e' = κ :=
      restrictedQuantumEulerOperator_basis_independent Y A hA s m hms φ deg hφ hunit hdeg2 hdeg
        L' L e' e
    have h := homogeneousEulerEntries Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L' e' deg' hcoh i p
    dsimp only at h
    rw [hκ] at h
    exact h
  let v : J → X := fun j => toX (b j : ⨁ r : ℕ, HC' r)
  have hv : LinearIndependent ℂ v := by
    have h1 := b.linearIndependent.map' W.subtype W.ker_subtype
    exact h1.map' toX.toLinearMap toX.ker
  obtain ⟨hentries, hchar, hw⟩ := nativeMatrix_assembly (k := ℂ)
    (H := fun n => Singular.Cohomology ℂ T n) κ RY hscal (fun q w => q ∈ grade w)
    (fun L' e' deg' hcoh i p =>
      let h := key L' e' deg' hcoh i p
      ⟨h.1, (mem_grade _ _).mpr h.2⟩) v hv N hN
  refine ⟨hentries, fun i _ => hchar _, fun dJ hdJ => ?_⟩
  have hvd : ∀ j, ∃ x : Singular.Cohomology ℂ T (dJ j), v j = DirectSum.of _ (dJ j) x := by
    intro j
    obtain ⟨x, hx⟩ := hdJ j
    refine ⟨((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (dJ j)).toLinearEquiv.trans
      (complexBettiCompare T (dJ j))) x, ?_⟩
    change toX (b j : ⨁ r : ℕ, HC' r) = _
    rw [hx]
    change DirectSum.congrLinearEquiv _ _ = _
    rw [DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_of _ _ _
  have hweight := hw dJ hvd
  refine ⟨hweight, fun i hi => (mem_grade _ _).mpr ?_⟩
  have hgr := characteristicCoefficientGrading Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    W hW J b dJ N hdJ ?_ (fun l j => ⟨hentries l j, (mem_grade _ _).mp (hweight l j)⟩)
  · exact (hgr.1 i hi).2
  · exact hN

end HodgeAtoms
