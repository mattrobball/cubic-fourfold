module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Stability is preserved under section expansion: a genus-zero prestable expansion of a
stable map, contracting onto it with the extra-mark geometric fiber description and carrying
the first marking to the section, is stable. -/
@[blueprint "qstab2_expansion_stable"]
theorem qstab2ExpansionStable
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk Y.structureMap)))
    (n : ℕ) (h : β ≠ 0 ∨ 4 ≤ n + 1) :
    let sY := Y.structureMap
    let Stable (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      ((degreeStableMapProperty Y m β).prop
        (LocallyDiscrete.mk (op S))).FullSubcategory
    let curve (S : Over (Spec (.of ℂ))) (m : ℕ) : Stable S m ⥤ Over S.left :=
      ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
        PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver
    let Section (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      StructuredArrow (Over.mk (𝟙 S.left)) (curve S m)
    let underlying {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m) := η.obj.of.obj
    ∀ (S : Over (Spec (.of ℂ))) (D : Section S n)
      (F : MarkedMapObject sY S.hom (n + 1))
      (p : F.of.obj.curve.total ⟶ (underlying D.right).curve.total)
      (hbase : p ≫ (underlying D.right).curve.toBase = F.of.obj.curve.toBase),
      (p ≫ (underlying D.right).map = F.of.obj.map) →
      (∀ i : Fin n,
        F.of.obj.curve.marking i.succ ≫ p = (underlying D.right).curve.marking i) →
      (D.hom.left = F.of.obj.curve.marking 0 ≫ p) →
      extraMarkFiberDescription (Nat.succ_pos n) F.of.obj (underlying D.right)
        (Iso.refl _) p hbase D.hom.left (Over.w D.hom) →
      PrestableMap.IsStableMap F.of.obj := by
  intro _sY _Stable _curve _Section _underlying S D F p hbase _ _ _ hExtra
  exact isStableMap_of_extraMarkFiberDescription (Nat.succ_pos n) F.of.obj D.right.obj.of.obj
    F.of.property D.right.obj.of.property D.right.property.stable p hbase D.hom.left
    (Over.w D.hom) hExtra

end HodgeAtoms.Stack
