module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_section_inverse_full
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_section_inverse_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_section_inverse_ess_surj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A first-mark contraction with its induced section is an equivalence. -/
@[blueprint "qstab2_section_inverse"]
theorem qstab2SectionInverse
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
    let inclusion (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Stable S m ⥤ MarkedMapObject sY S.hom m := ObjectProperty.ι _
    let proj (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Stable S m := StructuredArrow.proj _ _
    let sectionCurve (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Over S.left := proj S m ⋙ curve S m
    let underlying {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m) := η.obj.of.obj
    ∀ (Φ : ∀ S, Stable S (n + 1) ⥤ Section S n)
      (ρ : ∀ S, curve S (n + 1) ⟶ Φ S ⋙ sectionCurve S n),
      (∀ S (η : Stable S (n + 1)),
        let ξδ := (Φ S).obj η
        let G := underlying ξδ.right
        let F := underlying η
        let r : F.curve.total ⟶ G.curve.total := ((ρ S).app η).left
        let δ : S.left ⟶ G.curve.total := ξδ.hom.left
        IsForgottenMarkFiberContraction F G 0 r (Over.w ((ρ S).app η)) ∧
        r ≫ G.map = F.map ∧
        (∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i) ∧
        δ = F.curve.marking 0 ≫ r)
      → ∀ S, (Φ S).IsEquivalence := by
  intro sY StableDef curveDef SectionDef _inclusionDef projDef sectionCurveDef underlyingDef Φ ρ hΦ S
  exact ⟨qstab2SectionInverseFaithful Y β n h Φ ρ hΦ S,
    qstab2SectionInverseFull Y β n h Φ ρ hΦ S,
    qstab2SectionInverseEssSurj Y β n h Φ ρ hΦ S⟩

end HodgeAtoms.Stack
