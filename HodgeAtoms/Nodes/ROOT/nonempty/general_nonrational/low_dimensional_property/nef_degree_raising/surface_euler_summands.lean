module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_euler_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.hodge_vanish_above
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.Order.Separable
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.FiberBundle.Proper
import TauCeti.Topology.FiberBundle.Separation

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical ContDiff Manifold

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Surface Euler summands for the restricted quantum Euler class on a smooth
connected projective surface `S` over `C`: for every `i > m`, `k_i = 2` (i.e.
`deg i = 4`), and `φ_i` lies in `H^4(S(C); C)`; the class `c₁(T_S)` lies in
`H^2(S(C); C)`; and the non-unit Euler element equals `c₁(T_S) - Σ_{i>m} t_i φ_i`,
with the first summand in `H^2(S(C); C) ⊗ 1` and the sum in
`H^4(S(C); C) ⊗_C Ĉ_S`. The basis classes `φ_i` are taken in total complex
singular cohomology through `restrictedBulkInsertion`. The proof uses
`hodgeTypeRange` (on a surface, `H^{p,p} = 0` for `p > 2`, and `φ_i ≠ 0` since
it is a basis vector). -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.surface_euler_summands"]
theorem surfaceEulerSummands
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
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k) :
    let V := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n
    let R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses S.structureMap))
      (energyOnEffectiveNumericalClasses S.structureMap A)
    let u : R := TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none)
    let t (i : {i : Fin (s + 1) // m < i.val}) : R :=
      TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some i))
    let unit : V := DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n)
      0 (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint S.over)))
    let bulk : Fin (s + 1) → V := restrictedBulkInsertion S s φ
    (∀ i : Fin (s + 1), m < i.val → deg i = 4) ∧
    (∀ i : Fin (s + 1), m < i.val →
      ∃ a : Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) 4,
        bulk i = DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 4 a) ∧
    (∃ (w : V ⊗[ℂ] R),
      restrictedEulerClass S A s m φ deg =
        (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 2
          (complexifiedTangentChernClass S) ⊗ₜ[ℂ] (1 : R)) + (unit ⊗ₜ[ℂ] u) + w ∧
      w = - ∑ i : {i : Fin (s + 1) // m < i.val}, (bulk i.1 ⊗ₜ[ℂ] (t i))) := by
  intro V R u t unit bulk
  have hdeg4 : ∀ i : Fin (s + 1), m < i.val → deg i = 4 := by
    intro i hi
    obtain ⟨k, hk2, hdegk⟩ := hdeg i hi
    obtain ⟨p, a, hdegp, hφi⟩ := hφ i
    have hpk : p = k := by omega
    have hp2 : 2 ≤ p := hpk ▸ hk2
    have hp_le : p ≤ 2 := by
      by_contra hlt
      push Not at hlt
      have ha0 : (complexCoefficients S.analyticPoint (2 * p)).1.1 a = 0 := by
        let d := TopologicalSpace.dim S.scheme
        have hd : d = 2 := SmoothOfRelativeDimension.dim_eq (f := S.structureMap) 2
        let _ : SmoothOfRelativeDimension d S.structureMap :=
          inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap)
        let _ : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ S.analyticPoint :=
          IsManifold.restrictScalars ℝ
            (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ S.analyticPoint)
        let _ : Module ℚ
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ)) (2 * p)).obj (Opposite.op (TopCat.of S.analyticPoint))) :=
          Module.compHom _ (algebraMap ℚ ℂ)
        let diagonal : Submodule ℂ
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ)) (2 * p)).obj (Opposite.op (TopCat.of S.analyticPoint))) :=
          (two_mul p).symm ▸ hodgeComponentULift (E := Fin d → ℂ) S.analyticPoint p p
        have hHdg : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree S p) =
            (diagonal.restrictScalars ℚ).comap (complexCoefficients S.analyticPoint (2 * p)).1.1 :=
          pureHodgeClass_eq_inverseImage p (complexCoefficients S.analyticPoint (2 * p)).1.1
            diagonal (pureHodgeStructureDegree S p)
            (pureHodgeStructureDegree_piece S p)
        have hmem : (complexCoefficients S.analyticPoint (2 * p)).1.1 a.1 ∈ diagonal :=
          (SetLike.ext_iff.mp hHdg a.1).mp a.property
        have hdeRham_bot : (deRhamClass (E := Fin d → ℂ) S.analyticPoint).2 p p = ⊥ :=
          hodgeVanishAbove S.analyticPoint d p p (Module.finrank_fin_fun ℂ) (Or.inl (by omega))
        have hcomp_bot : hodgeComponentULift (E := Fin d → ℂ) S.analyticPoint p p = ⊥ := by
          unfold hodgeComponentULift
          rw [hdeRham_bot]
          exact Submodule.map_bot _
        have hdiag_bot : diagonal = ⊥ := by
          dsimp only [diagonal]
          have hbot : ∀ {n : ℕ} (h : p + p = n),
              (h ▸ hodgeComponentULift (E := Fin d → ℂ) S.analyticPoint p p : Submodule ℂ _) = ⊥ := by
            intro n h
            cases h
            exact hcomp_bot
          exact hbot (two_mul p).symm
        rw [hdiag_bot, Submodule.mem_bot] at hmem
        exact hmem
      have hφ0 : (φ i).val = 0 := by
        rw [hφi, ha0, map_zero]
      have hne : φ i ≠ 0 := φ.ne_zero i
      exact hne (Subtype.ext hφ0)
    omega
  refine ⟨hdeg4, ?_, ?_⟩
  · intro i hi
    obtain ⟨p, a, hdegp, hφi⟩ := hφ i
    have hdeg_eq : deg i = 4 := hdeg4 i hi
    have h4 : 2 * p = 4 := by omega
    have hcast : ∀ {n : ℕ} (h : n = 4)
        (x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of S.analyticPoint))),
        ∃ b, DirectSum.of (fun r =>
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op (TopCat.of S.analyticPoint)) : Type))
          n x = DirectSum.of _ 4 b := by
      rintro _ rfl x
      exact ⟨x, rfl⟩
    obtain ⟨b, hb⟩ := hcast h4 ((complexCoefficients S.analyticPoint (2 * p)).1.1 a)
    refine ⟨((actualComplexPointSingularCohomologyULiftIso S.over ℂ 4).toLinearEquiv.trans
      (complexBettiCompare (TopCat.of (ComplexPoint S.over)) 4)) b, ?_⟩
    change complexPointULiftToBetti S.over (φ i).val = _
    rw [hφi, hb, complexPointULiftToBetti, DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_of _ _ _
  · refine ⟨- ∑ i : {i : Fin (s + 1) // m < i.val}, (bulk i.1 ⊗ₜ[ℂ] (t i)), ?_, rfl⟩
    have hbulk_eq : ∀ j : Fin (s + 1),
        DirectSum.congrLinearEquiv (fun r =>
          (actualComplexPointSingularCohomologyULiftIso S.over ℂ r).toLinearEquiv.trans
            ((Iso.refl _).trans
              ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
                (Classical.choose (betti_hc_cochain_comparison ℂ)
                  (TopCat.of (ComplexPoint S.over))))).toLinearEquiv)
          (φ j).val = bulk j := by
      intro j
      change DirectSum.congrLinearEquiv _ (φ j).val =
        DirectSum.congrLinearEquiv _ (φ j).val
      refine congrFun (congrArg DFunLike.coe (congrArg DirectSum.congrLinearEquiv
        (funext fun r => ?_))) _
      rw [← complexBettiCompare_eq_choose]
    unfold restrictedEulerClass
    dsimp only
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbulk_eq i.1, hdeg4 i.1 i.2]
    have hcoeff : ((1 : ℂ) - ((4 : ℕ) : ℂ) / 2) = -1 := by norm_num
    rw [hcoeff]
    change bulk i.1 ⊗ₜ[ℂ] ((-1 : ℂ) • t i) = -(bulk i.1 ⊗ₜ[ℂ] t i)
    rw [← TensorProduct.smul_tmul, neg_one_smul ℂ (bulk i.1), TensorProduct.neg_tmul]

end HodgeAtoms
