module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_section_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_degree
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

/-- Every compatible first-mark contraction reaches every section up to isomorphism. -/
@[blueprint "qstab2_section_inverse_ess_surj"]
theorem qstab2SectionInverseEssSurj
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
      → ∀ S, (Φ S).EssSurj := by
  intro sY Stable curve Section inclusion proj sectionCurve underlying Φ ρ hΦ S
  -- Comparison: a contraction of `F` onto the underlying stable map of a section `D`,
  -- carrying the first mark to `D`'s section, identifies `(Φ S).obj F` with `D`.
  have hcompare : ∀ (F : Stable S (n + 1)) (D : Section S n)
      (p : (underlying F).curve.total ⟶ (underlying D.right).curve.total)
      (hbase : p ≫ (underlying D.right).curve.toBase = (underlying F).curve.toBase)
      (hmap : p ≫ (underlying D.right).map = (underlying F).map)
      (hmarks : ∀ i : Fin n,
        (underlying F).curve.marking i.succ ≫ p = (underlying D.right).curve.marking i)
      (hsec : D.hom.left = (underlying F).curve.marking 0 ≫ p)
      (hfiber : IsForgottenMarkFiberContraction (underlying F) (underlying D.right)
        0 p hbase),
      Nonempty ((Φ S).obj F ≅ D) := by
    intro F D p hbase hmap hmarks hsec hfiber
    let G' : Stable S n := ((Φ S).obj F).right
    let rΦ : (underlying F).curve.total ⟶ (underlying G').curve.total :=
      ((ρ S).app F).left
    let δΦ : S.left ⟶ (underlying G').curve.total := ((Φ S).obj F).hom.left
    have hΦdata := hΦ S F
    have hfiberΦ : IsForgottenMarkFiberContraction (underlying F) (underlying G') 0 rΦ
        (Over.w ((ρ S).app F)) := hΦdata.1
    have hmapΦ : rΦ ≫ (underlying G').map = (underlying F).map := hΦdata.2.1
    have hmarksΦ : ∀ i : Fin n, (underlying F).curve.marking i.succ ≫ rΦ =
        (underlying G').curve.marking i := hΦdata.2.2.1
    have hsecΦ : δΦ = (underlying F).curve.marking 0 ≫ rΦ := hΦdata.2.2.2
    haveI : IsGrothendieckProjective Y.structureMap :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
    have hdeg : ∀ {m : ℕ} (η : Stable S m),
        homologicalDegreeSubstackCondition Y.scheme Y.structureMap m S η.obj β := by
      intro m η
      exact (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap m S η.obj β).mpr
        (degreeStableMapProperty_degree η.property)
    have hstable : ∀ {m : ℕ} (η : Stable S m),
        (stableMapObjectProperty Y.structureMap m).prop (LocallyDiscrete.mk (op S)) η.obj := by
      intro m η
      exact degreeStableMapProperty_stable η.property
    obtain ⟨e, he, -⟩ := qstab2Part1CompatUniqueness Y (n + 1) S
      ⟨F.obj, hstable F⟩ β
      (Nat.succ_pos n) ⟨D.right.obj, hstable D.right⟩ (hdeg D.right) p hbase hmap hmarks hfiber
      ⟨G'.obj, hstable G'⟩ (hdeg G') rΦ (Over.w ((ρ S).app F)) hmapΦ hmarksΦ hfiberΦ
    have hδ : δΦ = D.hom.left ≫ e.hom.hom.iso.hom.hom.curve.hom := by
      calc δΦ = (underlying F).curve.marking 0 ≫ rΦ := hsecΦ
        _ = (underlying F).curve.marking 0 ≫
              (p ≫ e.hom.hom.iso.hom.hom.curve.hom) := by rw [he]
        _ = ((underlying F).curve.marking 0 ≫ p) ≫
              e.hom.hom.iso.hom.hom.curve.hom := (Category.assoc _ _ _).symm
        _ = D.hom.left ≫ e.hom.hom.iso.hom.hom.curve.hom :=
          congrArg (fun t => t ≫ e.hom.hom.iso.hom.hom.curve.hom) hsec.symm
    let eiso : D.right ≅ G' :=
      ObjectProperty.isoMk (P := (degreeStableMapProperty Y n β).prop
        (LocallyDiscrete.mk (op S))) (Core.isoMk e.hom.hom.iso)
    exact ⟨(StructuredArrow.isoMk eiso (by
      apply Over.OverMorphism.ext
      exact hδ.symm)).symm⟩
  refine ⟨fun D => ?_⟩
  -- Expansion: first the prestable expansion, then its stability and degree.
  obtain ⟨Fpre, p, hbase, hmap, hmarks, hsec, hfiber, hfiberDesc⟩ :=
    qstab2SectionExpansion Y β n h S D
  have hstable : PrestableMap.IsStableMap Fpre.of.obj :=
    qstab2ExpansionStable Y β n h S D Fpre p hbase hmap hmarks hsec hfiberDesc
  have hdeg := qstab2ExpansionDegree Y β n h S D Fpre p hbase hmap hmarks hsec hfiber hstable
  let F : Stable S (n + 1) :=
    ⟨Fpre, degreeStableMapProperty_intro hdeg
      (stableMapObjectProperty_prop_iff.mpr hstable)⟩
  obtain ⟨iso⟩ := hcompare F D p hbase hmap hmarks hsec hfiber
  exact ⟨F, ⟨iso⟩⟩

end HodgeAtoms.Stack
