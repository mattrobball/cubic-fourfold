module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack

/-- Fibre integration of a divisor class along a prestable curve family `π : C ⟶ T` over a smooth
integral projective base `T` of dimension `d`, where every fibre maps to `Y` with integral homology
class `β`: pairing `p₁^* D ∪ p₂^* α` with the cycle class of `φ_* (π^* [T]_d)` equals `⟨D, β_ℂ⟩`
times the pairing of `α` with the cycle class of `e_* [T]_d`. -/
@[blueprint "nodal_curve_family_fiber_integral"]
theorem nodalCurveFamily_fiberIntegral
    (Y Z W : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    (p₁ : W ⟶ Y) (p₂ : W ⟶ Z)
    (n d : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y))
    (T : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [SmoothOfRelativeDimension d T.hom]
    (eta : (markedMapSlicePseudofunctor Y.hom n).obj ⟨op T⟩)
    (hdeg : markedMapDegreeLocus Y.left Y.hom n T (inferInstance : LocallyOfFiniteType T.hom)
      eta β = Set.univ)
    (e : T ⟶ Z)
    (φ : Over.mk (eta.of.obj.curve.toBase ≫ T.hom) ⟶ W)
    (hφ₁ : φ ≫ p₁ = Over.homMk
      (eta.of.obj.map ≫ pullback.fst Y.hom T.hom) (by
        change (eta.of.obj.map ≫ pullback.fst Y.hom T.hom) ≫ Y.hom =
          eta.of.obj.curve.toBase ≫ T.hom
        rw [Category.assoc, pullback.condition, ← Category.assoc, eta.of.obj.w]))
    (hφ₂ : φ ≫ p₂ = Over.homMk eta.of.obj.curve.toBase rfl ≫ e) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y)
    let TZ : TopCat.{0} := TopCat.of (ComplexPoint Z)
    let TW : TopCat.{0} := TopCat.of (ComplexPoint W)
    let p₁Top : TW ⟶ TY := complexAnalytification.map p₁
    let p₂Top : TW ⟶ TZ := complexAnalytification.map p₂
    let βℂ : Homology ℂ TY 2 :=
      HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison TY 2 β)
    let C : Over (Spec (.of ℂ)) := Over.mk (eta.of.obj.curve.toBase ≫ T.hom)
    let π : C ⟶ T := Over.homMk eta.of.obj.curve.toBase rfl
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
    letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType T.hom)
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Z.hom)
    letI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType W.hom)
    letI : PrestableFamily π.left := eta.of.obj.curve.prestableFamily
    letI : IsProper π.left := inferInstance
    letI : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (π.left ≫ T.hom))
    letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
    letI : π.left.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    letI : SyntomicOfRelativeDimension 1 π.left := PrestableFamily.syntomic π.left
    letI : AlgebraicGeometry.Flat π.left := inferInstance
    letI : PureRelativeDimension 1 π.left := inferInstance
    letI : e.left.IsOver (Spec (.of ℂ)) := ⟨Over.w e⟩
    letI : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
    letI : IsProper e.left := by
      have : IsProper (e.left ≫ Z.hom) := by rw [Over.w e]; exact inferInstance
      exact IsProper.of_comp e.left Z.hom
    letI : IsProper φ.left := by
      have : IsProper (φ.left ≫ W.hom) := by
        rw [Over.w φ]; exact inferInstanceAs (IsProper (π.left ≫ T.hom))
      exact IsProper.of_comp φ.left W.hom
    let tFund : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left (d : ℤ)) :=
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))
    ∀ (D : TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (α : TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)),
      mixedKroneckerPairing ℂ TW (2 * (d + 1))
          ((ordinaryCohomologyPullback ℂ p₁Top.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D) *
            ordinaryCohomologyPullback ℂ p₂Top.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
                (2 * d) α)) (2 * (d + 1)))
          (projectiveCycleClass W ((d + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tFund))) =
        (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom βℂ *
          mixedKroneckerPairing ℂ TZ (2 * d) α
            (projectiveCycleClass Z (d : ℤ)
              (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ e.left).toIntLinearMap tFund)) := by
  have : CompactSpace T.left := QuasiCompact.compactSpace_of_compactSpace T.hom
  obtain ⟨x, -, hx⟩ := IsClosed.exists_closed_singleton (X := T.left) isClosed_univ
    Set.univ_nonempty
  let t₀ : Spec (.of ℂ) ⟶ T.left := pointOfClosedPoint T.hom x hx
  have ht₀ : t₀ ≫ T.hom = 𝟙 _ := pointOfClosedPoint_comp T.hom x hx
  have hA := nodalCurveFamily_fiberPointReduction Y Z W p₁ p₂ n d T eta e φ hφ₂ t₀ ht₀
  have hB := nodalCurveFamily_fiberPointDegree Y W p₁ n β T eta φ hφ₁ t₀ ht₀
    (by rw [hdeg]; trivial)
  intros
  rename_i D α
  exact (hA D α).trans (congrArg (· * _) (hB D))

end HodgeAtoms.Stack
