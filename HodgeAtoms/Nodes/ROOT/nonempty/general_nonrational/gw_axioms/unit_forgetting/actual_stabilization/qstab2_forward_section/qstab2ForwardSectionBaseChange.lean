module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_input_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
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

/-- The section pullback along `a : T ⟶ S`, lying over the canonical pullback `PT` of
degree-`β` stable `n`-marked maps: on objects the section is carried to
`pullback.lift (a.left ≫ δ) (𝟙 _)` into the pulled-back curve. -/
private def qstab2SectionPull
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk Y.structureMap)))
    (n : ℕ) (S T : Over (Spec (.of ℂ))) (a : T ⟶ S) :
    let Stable (U : Over (Spec (.of ℂ))) :=
      ((degreeStableMapProperty Y n β).prop
        (LocallyDiscrete.mk (op U))).FullSubcategory
    let curve (U : Over (Spec (.of ℂ))) : Stable U ⥤ Over U.left :=
      ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
        PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver
    StructuredArrow (Over.mk (𝟙 S.left)) (curve S) ⥤
      StructuredArrow (Over.mk (𝟙 T.left)) (curve T) := by
  intro Stable curve
  haveI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  let PT : Stable S ⥤ Stable T := (degreeStableMapProperty Y n β).map a.op.toLoc
  let underlying {U : Over (Spec (.of ℂ))} (η : Stable U) := η.obj.of.obj
  have hcurve_map : ∀ {U : Over (Spec (.of ℂ))} {X X' : Stable U} (g : X ⟶ X'),
      ((curve U).map g).left = g.hom.iso.hom.hom.curve.hom :=
    fun g => rfl
  have hPTmap : ∀ {X X' : Stable S} (g : X ⟶ X'),
      ((PT.map g).hom).iso.hom.hom.curve.hom =
        pullback.map (underlying X).curve.toBase a.left
          (underlying X').curve.toBase a.left
          g.hom.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id]
              exact (g.hom.iso.hom.hom.curve.hom_comp_toBase).symm)
          (by simp) := by
    intro X X' g
    have h1 : (PT.map g).hom = (markedMapPull Y.structureMap n a).map g.hom := by
      show ((markedMapSlicePseudofunctor Y.structureMap n).map
        a.op.toLoc).toFunctor.map g.hom = _
      exact markedMapSlicePseudofunctor_map_map Y.structureMap n a.op.toLoc g.hom
    rw [h1]
    exact MarkedMapPrestack.pull_map_curve a g.hom
  let δf : ∀ D : StructuredArrow (Over.mk (𝟙 S.left)) (curve S),
      T.left ⟶ pullback (underlying D.right).curve.toBase a.left :=
    fun D => pullback.lift (a.left ≫ D.hom.left) (𝟙 T.left) (by
      have hw : D.hom.left ≫ (underlying D.right).curve.toBase = 𝟙 S.left :=
        D.hom.w
      exact calc (a.left ≫ D.hom.left) ≫ (underlying D.right).curve.toBase
          = a.left ≫ (D.hom.left ≫ (underlying D.right).curve.toBase) :=
            Category.assoc _ _ _
        _ = a.left ≫ 𝟙 S.left := by rw [hw]
        _ = 𝟙 T.left ≫ a.left := by rw [Category.comp_id, Category.id_comp])
  have hδf_fst : ∀ D : StructuredArrow (Over.mk (𝟙 S.left)) (curve S),
      δf D ≫ pullback.fst (underlying D.right).curve.toBase a.left =
        a.left ≫ D.hom.left :=
    fun D => pullback.lift_fst _ _ _
  have hδf_snd : ∀ D : StructuredArrow (Over.mk (𝟙 S.left)) (curve S),
      δf D ≫ pullback.snd (underlying D.right).curve.toBase a.left =
        𝟙 T.left :=
    fun D => pullback.lift_snd _ _ _
  have htri : ∀ {X Y Sc T : Scheme.{0}} {p : X ⟶ Sc} {q : Y ⟶ Sc} {a : T ⟶ Sc}
      {r : X ⟶ Y} (hr : r ≫ q = p) {d : Sc ⟶ X} {d' : Sc ⟶ Y}
      (hd : d ≫ r = d') (hdp : d ≫ p = 𝟙 Sc),
      pullback.lift (a ≫ d) (𝟙 T)
          (by simp only [Category.assoc, hdp, Category.comp_id, Category.id_comp]) ≫
        pullback.map p a q a r (𝟙 T) (𝟙 Sc)
          (by rw [Category.comp_id]; exact hr.symm) (by simp) =
      pullback.lift (a ≫ d') (𝟙 T)
        (by simp only [Category.assoc, ← hd, hr, hdp, Category.comp_id,
          Category.id_comp]) := by
    intro X Y Sc T p q a r hr d d' hd hdp
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_fst, hd]
    · simp only [pullback.map, Category.assoc, pullback.lift_snd_assoc,
        pullback.lift_snd, Category.comp_id, Category.id_comp]
  exact
    { obj := fun D => @StructuredArrow.mk _ _ _ _ (Over.mk (𝟙 T.left))
        (PT.obj D.right) (curve T)
        (Over.homMk (δf D) (hδf_snd D))
      map := fun {D D'} f => StructuredArrow.homMk (PT.map f.right) (by
        apply Over.OverMorphism.ext
        show δf D ≫ ((curve T).map (PT.map f.right)).left = δf D'
        rw [hcurve_map, hPTmap]
        have hf : D.hom.left ≫ f.right.hom.iso.hom.hom.curve.hom = D'.hom.left :=
          congrArg (fun φ => φ.left) (StructuredArrow.w f)
        exact htri f.right.hom.iso.hom.hom.curve.hom_comp_toBase hf D.hom.w)
      map_id := by
        intro D
        apply StructuredArrow.hom_ext
        simp only [StructuredArrow.homMk_right, StructuredArrow.id_right,
          StructuredArrow.mk_right, PT.map_id]
      map_comp := by
        intro D D' D'' f g
        apply StructuredArrow.hom_ext
        simp only [StructuredArrow.homMk_right, StructuredArrow.comp_right,
          PT.map_comp] }

/-- Base-change functors and the canonical comparison for the first-mark stabilization. -/
@[blueprint "qstab2_forward_section_base_change"]
theorem qstab2ForwardSectionBaseChange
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
      (hContraction : ∀ S (η : Stable S (n + 1)),
        IsForgottenMarkFiberContraction (underlying η)
          (underlying ((Φ S).obj η).right) 0 ((ρ S).app η).left
          (Over.w ((ρ S).app η))) →
      (hData : ∀ S (η : Stable S (n + 1)),
        let ξδ := (Φ S).obj η
        let G := underlying ξδ.right
        let F := underlying η
        let r : F.curve.total ⟶ G.curve.total := ((ρ S).app η).left
        let δ : S.left ⟶ G.curve.total := ξδ.hom.left
        r ≫ G.map = F.map ∧
        (∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i) ∧
        δ = F.curve.marking 0 ≫ r) →
      ∀ (S T : Over (Spec (.of ℂ))) (a : T ⟶ S),
        ∃ (PS : Stable S (n + 1) ⥤ Stable T (n + 1))
          (PT : Stable S n ⥤ Stable T n)
          (PD : Section S n ⥤ Section T n)
          (hPS : PS ⋙ inclusion T (n + 1) =
            inclusion S (n + 1) ⋙ markedMapPull sY (n + 1) a)
          (hPT : PT ⋙ inclusion T n =
            inclusion S n ⋙ markedMapPull sY n a)
          (hPD : PD ⋙ proj T n = proj S n ⋙ PT)
          (χ : PS ⋙ Φ T ≅ Φ S ⋙ PD),
          let pS := fun η : Stable S (n + 1) =>
            eqToHom (congrArg (fun f => (f.obj η).of.obj.curve.total) hPS) ≫
              pullback.fst (underlying η).curve.toBase a.left
          let pD := fun D : Section S n =>
            eqToHom (congrArg (fun f => (f.obj D).obj.of.obj.curve.total) hPD) ≫
              eqToHom (congrArg (fun f => (f.obj D.right).of.obj.curve.total) hPT) ≫
              pullback.fst (underlying D.right).curve.toBase a.left
          (∀ D, (PD.obj D).hom.left ≫ pD D = a.left ≫ D.hom.left) ∧
          ∀ η, ((ρ T).app (PS.obj η)).left ≫
              ((sectionCurve T n).map (χ.hom.app η)).left ≫ pD ((Φ S).obj η) =
            pS η ≫ ((ρ S).app η).left := by
  intro sY Stable curve Section inclusion proj sectionCurve underlying Φ ρ
    hContraction hData S T a
  haveI : ∀ m : ℕ, (degreeStableMapProperty Y m β).IsClosedUnderMapObj :=
    fun m => degreeStableMapProperty_isClosed Y m β
  haveI : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let PS : Stable S (n + 1) ⥤ Stable T (n + 1) :=
    (degreeStableMapProperty Y (n + 1) β).map a.op.toLoc
  let PT : Stable S n ⥤ Stable T n :=
    (degreeStableMapProperty Y n β).map a.op.toLoc
  have hPS : PS ⋙ inclusion T (n + 1) =
      inclusion S (n + 1) ⋙ markedMapPull sY (n + 1) a := rfl
  have hPT : PT ⋙ inclusion T n =
      inclusion S n ⋙ markedMapPull sY n a := rfl
  let PD : Section S n ⥤ Section T n := qstab2SectionPull Y β n S T a
  have hPD : PD ⋙ proj T n = proj S n ⋙ PT := rfl
  have hPDmapright : ∀ {D D' : Section S n} (f : D ⟶ D'),
      (PD.map f).right = PT.map f.right := fun f => rfl
  have hPDfst : ∀ D : Section S n,
      (PD.obj D).hom.left ≫ pullback.fst (underlying D.right).curve.toBase a.left =
        a.left ≫ D.hom.left :=
    fun D => pullback.lift_fst _ _ _
  have hcurve_map : ∀ {U : Over (Spec (.of ℂ))} {m : ℕ} {X X' : Stable U m}
      (g : X ⟶ X'), ((curve U m).map g).left = g.hom.iso.hom.hom.curve.hom := by
    intro U m X X' g
    rfl
  have hstable : ∀ {U : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable U m),
      (stableMapObjectProperty Y.structureMap m).prop
        (LocallyDiscrete.mk (op U)) η.obj := by
    intro U m η
    exact (markedStableMapDegreeObjectProperty_prop_iff.mp η.property).2
  have hdegcond : ∀ {U : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable U m),
      homologicalDegreeSubstackCondition Y.scheme Y.structureMap m U η.obj β := by
    intro U m η
    rw [homologicalDegreeSubstackCondition_iff]
    exact (markedStableMapDegreeObjectProperty_prop_iff.mp η.property).1
  let rep : ∀ {U : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable U m),
      (stableMapSlicePseudofunctor Y.structureMap m).obj
        (LocallyDiscrete.mk (op U)) :=
    fun η => ⟨η.obj, hstable η⟩
  have hbaseOf : ∀ (U : Over (Spec (.of ℂ))) (η : Stable U (n + 1)),
      ((ρ U).app η).left ≫
          (rep ((Φ U).obj η).right).obj.of.obj.curve.toBase =
        (rep η).obj.of.obj.curve.toBase := by
    intro U η
    exact Over.w _
  have hmapOf : ∀ (U : Over (Spec (.of ℂ))) (η : Stable U (n + 1)),
      ((ρ U).app η).left ≫ (underlying ((Φ U).obj η).right).map =
        (underlying η).map :=
    fun U η => (hData U η).1
  have hmarksOf : ∀ (U : Over (Spec (.of ℂ))) (η : Stable U (n + 1)) (i : Fin n),
      (underlying η).curve.marking i.succ ≫ ((ρ U).app η).left =
        (underlying ((Φ U).obj η).right).curve.marking i :=
    fun U η => (hData U η).2.1
  have hfiberOf : ∀ (U : Over (Spec (.of ℂ))) (η : Stable U (n + 1)),
      IsForgottenMarkFiberContraction (rep η).obj.of.obj
        (rep ((Φ U).obj η).right).obj.of.obj ⟨0, Nat.succ_pos n⟩
        ((ρ U).app η).left (hbaseOf U η) := by
    intro U η
    exact hContraction U η
  have hδOf : ∀ (U : Over (Spec (.of ℂ))) (η : Stable U (n + 1)),
      ((Φ U).obj η).hom.left =
        (underlying η).curve.marking 0 ≫ ((ρ U).app η).left :=
    fun U η => (hData U η).2.2
  have hρnat : ∀ {U : Over (Spec (.of ℂ))} {X X' : Stable U (n + 1)} (u : X ⟶ X'),
      u.hom.iso.hom.hom.curve.hom ≫ ((ρ U).app X').left =
        ((ρ U).app X).left ≫
          ((Φ U).map u).right.hom.iso.hom.hom.curve.hom := by
    intro U X X' u
    exact congrArg (fun φ => φ.left) ((ρ U).naturality u)
  have hPmapcurve : ∀ {m : ℕ} {X X' : Stable S m} (g : X ⟶ X'),
      ((((degreeStableMapProperty Y m β).map a.op.toLoc).map g).hom).iso.hom.hom.curve.hom =
        pullback.map (underlying X).curve.toBase a.left
          (underlying X').curve.toBase a.left
          g.hom.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id]
              exact (g.hom.iso.hom.hom.curve.hom_comp_toBase).symm)
          (by simp) := by
    intro m X X' g
    have h1 : (((degreeStableMapProperty Y m β).map a.op.toLoc).map g).hom =
        (markedMapPull Y.structureMap m a).map g.hom := by
      show ((markedMapSlicePseudofunctor Y.structureMap m).map
        a.op.toLoc).toFunctor.map g.hom = _
      exact markedMapSlicePseudofunctor_map_map Y.structureMap m a.op.toLoc g.hom
    rw [h1]
    exact MarkedMapPrestack.pull_map_curve a g.hom
  have hPSmapcurve : ∀ {X X' : Stable S (n + 1)} (g : X ⟶ X'),
      ((PS.map g).hom).iso.hom.hom.curve.hom =
        pullback.map (underlying X).curve.toBase a.left
          (underlying X').curve.toBase a.left
          g.hom.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id]
              exact (g.hom.iso.hom.hom.curve.hom_comp_toBase).symm)
          (by simp) :=
    fun g => hPmapcurve g
  have hPTmapcurve : ∀ {X X' : Stable S n} (g : X ⟶ X'),
      ((PT.map g).hom).iso.hom.hom.curve.hom =
        pullback.map (underlying X).curve.toBase a.left
          (underlying X').curve.toBase a.left
          g.hom.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id]
              exact (g.hom.iso.hom.hom.curve.hom_comp_toBase).symm)
          (by simp) :=
    fun g => hPmapcurve g
  let repMapIso : ∀ {U : Over (Spec (.of ℂ))} {m : ℕ} {X X' : Stable U m},
      (X ⟶ X') → (rep X ≅ rep X') :=
    fun {U m X X'} f => ObjectProperty.isoMk
      ((stableMapObjectProperty Y.structureMap m).prop
        (LocallyDiscrete.mk (op U))) (Core.isoMk f.hom.iso)
  let stableMapIso : ∀ {U : Over (Spec (.of ℂ))} {m : ℕ} {X X' : Stable U m},
      (rep X ≅ rep X') → (X ≅ X') :=
    fun {U m X X'} e => ObjectProperty.isoMk
      ((degreeStableMapProperty Y m β).prop
        (LocallyDiscrete.mk (op U))) (Core.isoMk e.hom.hom.iso)
  have hrepMapIso_hom : ∀ {U : Over (Spec (.of ℂ))} {m : ℕ} {X X' : Stable U m}
      (f : X ⟶ X'), (repMapIso f).hom.hom = f.hom := by
    intro U m X X' f
    rfl
  have hstableMapIso_hom : ∀ {U : Over (Spec (.of ℂ))} {m : ℕ}
      {X X' : Stable U m} (e : rep X ≅ rep X'),
      (stableMapIso e).hom.hom = e.hom.hom := by
    intro U m X X' e
    rfl
  have hrepMapIso_curve : ∀ {U : Over (Spec (.of ℂ))} {m : ℕ} {X X' : Stable U m}
      (f : X ⟶ X'),
      ((repMapIso f).hom.hom).iso.hom.hom.curve.hom =
        f.hom.iso.hom.hom.curve.hom := by
    intro U m X X' f
    rw [hrepMapIso_hom]
  have hstableMapIso_curve : ∀ {U : Over (Spec (.of ℂ))} {m : ℕ}
      {X X' : Stable U m} (e : rep X ≅ rep X'),
      ((stableMapIso e).hom.hom).iso.hom.hom.curve.hom =
        e.hom.hom.iso.hom.hom.curve.hom := by
    intro U m X X' e
    rw [hstableMapIso_hom]
  let rPull : ∀ η : Stable S (n + 1),
      pullback (underlying η).curve.toBase a.left ⟶
        pullback (underlying ((Φ S).obj η).right).curve.toBase a.left :=
    fun η => pullback.map _ _ _ _ ((ρ S).app η).left (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id]; exact (hbaseOf S η).symm) (by simp)
  have hrPull : ∀ η : Stable S (n + 1),
      rPull η = pullback.map (underlying η).curve.toBase a.left
        (underlying ((Φ S).obj η).right).curve.toBase a.left
        ((ρ S).app η).left (𝟙 T.left) (𝟙 S.left)
        (by rw [Category.comp_id]; exact (hbaseOf S η).symm) (by simp) :=
    fun η => rfl
  have hmapfst : ∀ η : Stable S (n + 1),
      rPull η ≫ pullback.fst (underlying ((Φ S).obj η).right).curve.toBase a.left =
        pullback.fst (underlying η).curve.toBase a.left ≫ ((ρ S).app η).left := by
    intro η
    rw [hrPull]
    exact pullback.lift_fst _ _ _
  have hBCdata := fun η => qstab2Part1CompatBaseChange Y (n + 1) S (rep η) β
    (Nat.succ_pos n) (rep ((Φ S).obj η).right) (hdegcond ((Φ S).obj η).right)
    ((ρ S).app η).left (hbaseOf S η) (hmapOf S η) (hmarksOf S η) (hfiberOf S η)
    T a
  have hex : ∀ η : Stable S (n + 1),
      ∃! e : rep ((Φ T).obj (PS.obj η)).right ≅
          ((stableMapSlicePseudofunctor Y.structureMap n).map a.op.toLoc).toFunctor.obj
            (rep ((Φ S).obj η).right),
        ((ρ T).app (PS.obj η)).left ≫ e.hom.hom.iso.hom.hom.curve.hom =
          rPull η := by
    intro η
    obtain ⟨hdegpull, hrbase, hmapPull, hmarksPull, hfiberPull⟩ := hBCdata η
    exact qstab2Part1CompatUniqueness Y (n + 1) T (rep (PS.obj η)) β
      (Nat.succ_pos n) (rep ((Φ T).obj (PS.obj η)).right)
      (hdegcond ((Φ T).obj (PS.obj η)).right) ((ρ T).app (PS.obj η)).left
      (hbaseOf T _) (hmapOf T _) (hmarksOf T _) (hfiberOf T _)
      (((stableMapSlicePseudofunctor Y.structureMap n).map a.op.toLoc).toFunctor.obj
        (rep ((Φ S).obj η).right))
      hdegpull (rPull η) hrbase hmapPull hmarksPull hfiberPull
  choose e he _huniq using hex
  let eStable : ∀ η : Stable S (n + 1),
      ((Φ T).obj (PS.obj η)).right ≅ PT.obj ((Φ S).obj η).right :=
    fun η => @stableMapIso T n _ (PT.obj ((Φ S).obj η).right) (e η)
  have heStable_hom : ∀ η : Stable S (n + 1),
      (eStable η).hom.hom = (e η).hom.hom :=
    fun η => @hstableMapIso_hom T n _ (PT.obj ((Φ S).obj η).right) (e η)
  have heStable_curve : ∀ η : Stable S (n + 1),
      ((eStable η).hom.hom).iso.hom.hom.curve.hom =
        (e η).hom.hom.iso.hom.hom.curve.hom :=
    fun η => @hstableMapIso_curve T n _ (PT.obj ((Φ S).obj η).right) (e η)
  have hmarkfst : ∀ η : Stable S (n + 1),
      (underlying (PS.obj η)).curve.marking 0 ≫
          pullback.fst (underlying η).curve.toBase a.left =
        a.left ≫ (underlying η).curve.marking 0 :=
    fun η => PointedPrestableFamily.pullback_marking_fst _ _ _
  have hmarksnd : ∀ η : Stable S (n + 1),
      (underlying (PS.obj η)).curve.marking 0 ≫
          pullback.snd (underlying η).curve.toBase a.left = 𝟙 T.left :=
    fun η => (underlying (PS.obj η)).curve.marking_comp_toBase 0
  have hmT : ∀ η : Stable S (n + 1), (underlying (PS.obj η)).curve.marking 0 =
      pullback.lift (a.left ≫ (underlying η).curve.marking 0) (𝟙 T.left)
        (by have h0 := (underlying η).curve.marking_comp_toBase 0
            exact calc (a.left ≫ (underlying η).curve.marking 0) ≫
                  (underlying η).curve.toBase
                = a.left ≫ ((underlying η).curve.marking 0 ≫
                    (underlying η).curve.toBase) := Category.assoc _ _ _
              _ = a.left ≫ 𝟙 S.left := by rw [h0]
              _ = 𝟙 T.left ≫ a.left := by
                  rw [Category.comp_id, Category.id_comp]) := by
    intro η
    refine pullback.hom_ext (f := (underlying η).curve.toBase) (g := a.left) ?_ ?_
    · exact (hmarkfst η).trans (pullback.lift_fst _ _ _).symm
    · exact (hmarksnd η).trans (pullback.lift_snd _ _ _).symm
  have htri2 : ∀ {X Y Sc Tb : Scheme.{0}} {p : X ⟶ Sc} {q : Y ⟶ Sc} {a : Tb ⟶ Sc}
      {r : X ⟶ Y} (hr : r ≫ q = p) {d : Sc ⟶ X} {d' : Sc ⟶ Y}
      (hd : d ≫ r = d') (hdp : d ≫ p = 𝟙 Sc),
      pullback.lift (a ≫ d) (𝟙 Tb)
          (by simp only [Category.assoc, hdp, Category.comp_id, Category.id_comp]) ≫
        pullback.map p a q a r (𝟙 Tb) (𝟙 Sc)
          (by rw [Category.comp_id]; exact hr.symm) (by simp) =
      pullback.lift (a ≫ d') (𝟙 Tb)
        (by simp only [Category.assoc, ← hd, hr, hdp, Category.comp_id,
          Category.id_comp]) := by
    intro X Y Sc Tb p q a r hr d d' hd hdp
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_fst, hd]
    · simp only [pullback.map, Category.assoc, pullback.lift_snd_assoc,
        pullback.lift_snd, Category.comp_id, Category.id_comp]
  have hχw : ∀ η : Stable S (n + 1),
      ((Φ T).obj (PS.obj η)).hom ≫ (curve T n).map (eStable η).hom =
        (PD.obj ((Φ S).obj η)).hom := by
    intro η
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, hcurve_map]
    rw [hδOf T (PS.obj η), hmT η]
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun θ : (underlying (PS.obj η)).curve.total ⟶
        pullback (underlying ((Φ S).obj η).right).curve.toBase a.left =>
      pullback.lift (a.left ≫ (underlying η).curve.marking 0) (𝟙 T.left) _ ≫ θ)
      ((congrArg (fun θ => ((ρ T).app (PS.obj η)).left ≫ θ)
        (heStable_curve η)).trans (he η))) ?_
    rw [hrPull]
    exact htri2 (hbaseOf S η) (hδOf S η).symm
      ((underlying η).curve.marking_comp_toBase 0)
  let χ : PS ⋙ Φ T ≅ Φ S ⋙ PD :=
    NatIso.ofComponents (fun η => StructuredArrow.isoMk (eStable η) (hχw η)) (by
      intro η η' u
      obtain ⟨hdegpull', hrbase', hmapPull', hmarksPull', hfiberPull'⟩ := hBCdata η'
      obtain ⟨e0, _he0, huniq0⟩ := qstab2Part1CompatInputIso Y (n + 1) T
        (rep (PS.obj η)) β (Nat.succ_pos n)
        (rep ((Φ T).obj (PS.obj η)).right) (hdegcond ((Φ T).obj (PS.obj η)).right)
        ((ρ T).app (PS.obj η)).left (hbaseOf T _) (hmapOf T _) (hmarksOf T _)
        (hfiberOf T _)
        (rep (PS.obj η')) (hdegcond (PS.obj η')) (repMapIso (PS.map u)).hom
        (((stableMapSlicePseudofunctor Y.structureMap n).map a.op.toLoc).toFunctor.obj
          (rep ((Φ S).obj η').right))
        hdegpull' (rPull η') hrbase' hmapPull' hmarksPull' hfiberPull'
      have hcandL : ((ρ T).app (PS.obj η)).left ≫
            ((repMapIso ((Φ T).map (PS.map u)).right).trans (e η')).hom.hom.iso.hom.hom.curve.hom =
          (repMapIso (PS.map u)).hom.hom.iso.hom.hom.curve.hom ≫ rPull η' := by
        have h1 : ((repMapIso ((Φ T).map (PS.map u)).right).trans (e η')).hom.hom.iso.hom.hom.curve.hom =
            ((Φ T).map (PS.map u)).right.hom.iso.hom.hom.curve.hom ≫
              (e η').hom.hom.iso.hom.hom.curve.hom := by
          have step1 : ((repMapIso ((Φ T).map (PS.map u)).right).trans (e η')).hom.hom =
              (repMapIso ((Φ T).map (PS.map u)).right).hom.hom ≫
                (e η').hom.hom := rfl
          exact (congrArg (fun φ => φ.iso.hom.hom.curve.hom) step1).trans
            ((MarkedMapPrestack.crv_comp _ _).trans
              (congrArg (· ≫ (e η').hom.hom.iso.hom.hom.curve.hom)
                (hrepMapIso_curve _)))
        rw [h1]
        refine Eq.trans ?_ (congrArg (· ≫ rPull η') (hrepMapIso_curve (PS.map u)).symm)
        refine Eq.trans (Category.assoc _ _ _).symm ?_
        refine Eq.trans (congrArg (· ≫ (e η').hom.hom.iso.hom.hom.curve.hom)
          (hρnat (PS.map u)).symm) ?_
        refine Eq.trans (Category.assoc _ _ _) ?_
        exact congrArg (fun θ => (PS.map u).hom.iso.hom.hom.curve.hom ≫ θ)
          (he η')
      have hcomp : ∀ {X Y V Z Sc Tb : Scheme.{0}} {p : X ⟶ Sc} {q : Y ⟶ Sc} {q' : Z ⟶ Sc}
          {pV : V ⟶ Sc} {a : Tb ⟶ Sc} {r : X ⟶ Y} {c : Y ⟶ Z} {u : X ⟶ V} {r' : V ⟶ Z}
          (hr : r ≫ q = p) (hc : c ≫ q' = q) (hu : u ≫ pV = p) (hr' : r' ≫ q' = pV)
          (hnat : u ≫ r' = r ≫ c),
          pullback.map p a q a r (𝟙 Tb) (𝟙 Sc)
              (by rw [Category.comp_id]; exact hr.symm) (by simp) ≫
            pullback.map q a q' a c (𝟙 Tb) (𝟙 Sc)
              (by rw [Category.comp_id]; exact hc.symm) (by simp) =
          pullback.map p a pV a u (𝟙 Tb) (𝟙 Sc)
              (by rw [Category.comp_id]; exact hu.symm) (by simp) ≫
            pullback.map pV a q' a r' (𝟙 Tb) (𝟙 Sc)
              (by rw [Category.comp_id]; exact hr'.symm) (by simp) := by
        intro X Y V Z Sc Tb p q q' pV a r c u r' hr hc hu hr' hnat
        apply pullback.hom_ext
        · simp only [pullback.map, Category.assoc, pullback.lift_fst_assoc,
            pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
            Category.id_comp, Category.comp_id]
          rw [hnat]
        · simp only [pullback.map, Category.assoc, pullback.lift_fst_assoc,
            pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
            Category.id_comp, Category.comp_id]
      have hcandR : ((ρ T).app (PS.obj η)).left ≫
            ((e η).trans (repMapIso (PT.map ((Φ S).map u).right))).hom.hom.iso.hom.hom.curve.hom =
          (repMapIso (PS.map u)).hom.hom.iso.hom.hom.curve.hom ≫ rPull η' := by
        have h1 : ((e η).trans (repMapIso (PT.map ((Φ S).map u).right))).hom.hom.iso.hom.hom.curve.hom =
            (e η).hom.hom.iso.hom.hom.curve.hom ≫
              (PT.map ((Φ S).map u).right).hom.iso.hom.hom.curve.hom := by
          have step1 : ((e η).trans (repMapIso (PT.map ((Φ S).map u).right))).hom.hom =
              (e η).hom.hom ≫
                (repMapIso (PT.map ((Φ S).map u).right)).hom.hom := rfl
          exact (congrArg (fun φ => φ.iso.hom.hom.curve.hom) step1).trans
            ((MarkedMapPrestack.crv_comp _ _).trans
              (congrArg ((e η).hom.hom.iso.hom.hom.curve.hom ≫ ·)
                (hrepMapIso_curve _)))
        rw [h1]
        refine Eq.trans ?_ (congrArg (· ≫ rPull η') (hrepMapIso_curve (PS.map u)).symm)
        refine Eq.trans (Category.assoc _ _ _).symm ?_
        rw [he η, hPTmapcurve, hPSmapcurve u, hrPull, hrPull]
        exact hcomp (hbaseOf S η)
          ((Φ S).map u).right.hom.iso.hom.hom.curve.hom_comp_toBase
          (u.hom.iso.hom.hom.curve.hom_comp_toBase) (hbaseOf S η') (hρnat u)
      have hIsoEq := (huniq0 _ hcandL).trans (huniq0 _ hcandR).symm
      have hh := congrArg (fun φ => φ.hom) (congrArg Iso.hom hIsoEq)
      apply StructuredArrow.hom_ext
      show ((Φ T).map (PS.map u)).right ≫ (eStable η').hom =
        (eStable η).hom ≫ PT.map ((Φ S).map u).right
      apply ObjectProperty.hom_ext
      rw [ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.FullSubcategory.comp_hom, heStable_hom, heStable_hom,
        ← hrepMapIso_hom ((Φ T).map (PS.map u)).right,
        ← hrepMapIso_hom (PT.map ((Φ S).map u).right)]
      exact hh)
  have hpD : ∀ D : Section S n,
      eqToHom (congrArg (fun f => (f.obj D).obj.of.obj.curve.total) hPD) ≫
        eqToHom (congrArg (fun f => (f.obj D.right).of.obj.curve.total) hPT) ≫
          pullback.fst (underlying D.right).curve.toBase a.left =
        pullback.fst (underlying D.right).curve.toBase a.left := by
    intro D
    have e1 : eqToHom (congrArg (fun f => (f.obj D).obj.of.obj.curve.total) hPD) =
        𝟙 _ := rfl
    have e2 : eqToHom (congrArg (fun f => (f.obj D.right).of.obj.curve.total) hPT) =
        𝟙 _ := rfl
    exact (congrArg (fun θ => θ ≫
      eqToHom (congrArg (fun f => (f.obj D.right).of.obj.curve.total) hPT) ≫
        pullback.fst (underlying D.right).curve.toBase a.left) e1).trans
      ((congrArg (fun θ => 𝟙 _ ≫ θ ≫
        pullback.fst (underlying D.right).curve.toBase a.left) e2).trans
        ((Category.id_comp _).trans (Category.id_comp _)))
  have hpS : ∀ η : Stable S (n + 1),
      eqToHom (congrArg (fun f => (f.obj η).of.obj.curve.total) hPS) ≫
          pullback.fst (underlying η).curve.toBase a.left =
        pullback.fst (underlying η).curve.toBase a.left := by
    intro η
    have e1 : eqToHom (congrArg (fun f => (f.obj η).of.obj.curve.total) hPS) =
        𝟙 _ := rfl
    exact (congrArg (fun θ => θ ≫
      pullback.fst (underlying η).curve.toBase a.left) e1).trans
      (Category.id_comp _)
  refine Exists.intro PS ?_
  refine Exists.intro PT ?_
  refine Exists.intro PD ?_
  refine Exists.intro hPS ?_
  refine Exists.intro hPT ?_
  refine Exists.intro hPD ?_
  refine Exists.intro χ ?_
  refine ⟨?_, ?_⟩
  · intro D
    show (PD.obj D).hom.left ≫
        (eqToHom (congrArg (fun f => (f.obj D).obj.of.obj.curve.total) hPD) ≫
          eqToHom (congrArg (fun f => (f.obj D.right).of.obj.curve.total) hPT) ≫
            pullback.fst (underlying D.right).curve.toBase a.left) =
      a.left ≫ D.hom.left
    refine Eq.trans (congrArg (fun θ => (PD.obj D).hom.left ≫ θ) (hpD D)) ?_
    exact hPDfst D
  · intro η
    have hχcurve : ∀ η : Stable S (n + 1),
        ((sectionCurve T n).map (χ.hom.app η)).left =
          (e η).hom.hom.iso.hom.hom.curve.hom := by
      intro η
      show ((curve T n).map (eStable η).hom).left =
        (e η).hom.hom.iso.hom.hom.curve.hom
      rw [hcurve_map, heStable_curve]
    show ((ρ T).app (PS.obj η)).left ≫ ((sectionCurve T n).map (χ.hom.app η)).left ≫
        (eqToHom (congrArg (fun f => (f.obj ((Φ S).obj η)).obj.of.obj.curve.total) hPD) ≫
          eqToHom (congrArg (fun f => (f.obj ((Φ S).obj η).right).of.obj.curve.total) hPT) ≫
            pullback.fst (underlying ((Φ S).obj η).right).curve.toBase a.left) =
      (eqToHom (congrArg (fun f => (f.obj η).of.obj.curve.total) hPS) ≫
        pullback.fst (underlying η).curve.toBase a.left) ≫ ((ρ S).app η).left
    rw [hχcurve η]
    refine Eq.trans (congrArg (fun θ => ((ρ T).app (PS.obj η)).left ≫
      (e η).hom.hom.iso.hom.hom.curve.hom ≫ θ) (hpD ((Φ S).obj η))) ?_
    refine Eq.trans ?_ (congrArg (fun θ => θ ≫ ((ρ S).app η).left) (hpS η)).symm
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    rw [he η, hrPull]
    exact hmapfst η

end HodgeAtoms.Stack
