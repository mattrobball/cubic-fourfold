module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_section_expansion.trivial_smooth_unmarked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Every section of a degree-β stable map is the image of the first marking under a
genus-zero prestable expansion: a contraction from an (n+1)-marked genus-zero prestable
map onto the given map, preserving the map to `Y` and the shifted markings, with the
extra-mark geometric fiber description. -/
@[blueprint "qstab2_section_expansion"]
theorem qstab2SectionExpansion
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
    ∀ (S : Over (Spec (.of ℂ))) (D : Section S n),
      ∃ (F : MarkedMapObject sY S.hom (n + 1))
        (p : F.of.obj.curve.total ⟶ (underlying D.right).curve.total)
        (hbase : p ≫ (underlying D.right).curve.toBase = F.of.obj.curve.toBase),
        (p ≫ (underlying D.right).map = F.of.obj.map) ∧
        (∀ i : Fin n,
          F.of.obj.curve.marking i.succ ≫ p = (underlying D.right).curve.marking i) ∧
        (D.hom.left = F.of.obj.curve.marking 0 ≫ p) ∧
        IsForgottenMarkFiberContraction F.of.obj (underlying D.right) 0 p hbase ∧
        extraMarkFiberDescription (Nat.succ_pos n) F.of.obj (underlying D.right)
          (Iso.refl _) p hbase D.hom.left (Over.w D.hom) := by
  intro sY _Stable _curve _Section underlying S D
  let G : MarkedMapObject sY S.hom n := D.right.obj
  let δ : S.left ⟶ G.of.obj.curve.total := D.hom.left
  have hGgenus : GenusZero G.of.obj.curve.toBase := G.of.property
  have hGstab : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap G.of.obj :=
    D.right.property.stable
  by_cases hA : (Set.range δ ⊆ (G.of.obj.curve.toBase.smoothLocus : Set _)) ∧
      ∀ i : Fin n, Disjoint (Set.range δ) (Set.range (G.of.obj.curve.marking i))
  · obtain ⟨F, p, hbase, hmap, hmarks, hsec, hfiber, hdesc⟩ :=
      qstab2SectionExpansion_smooth Y n S G hGgenus hGstab δ (Over.w D.hom) hA.1 hA.2
    exact ⟨F, p, hbase, hmap, hmarks, hsec, hfiber, hdesc⟩
  · obtain ⟨F, p, hbase, hF, h1, h2, h3, h4, h5⟩ := exists_sectionExpansion
      (pullback.snd sY S.hom) n G.of.obj hGgenus δ (Over.w D.hom)
    exact ⟨⟨⟨F, hF⟩⟩, p, hbase, h1, h2, h3, h4 hGstab, h5⟩

end HodgeAtoms.Stack
