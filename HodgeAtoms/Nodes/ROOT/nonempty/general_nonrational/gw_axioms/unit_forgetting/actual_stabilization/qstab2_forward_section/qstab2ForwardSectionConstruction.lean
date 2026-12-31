module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1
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

/-- The objectwise first-mark stabilization functors and their basic contraction data. -/
@[blueprint "qstab2_forward_section_construction"]
theorem qstab2ForwardSectionConstruction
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
    let proj (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Stable S m := StructuredArrow.proj _ _
    let sectionCurve (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Over S.left := proj S m ⋙ curve S m
    let underlying {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m) := η.obj.of.obj
    ∃ (Φ : ∀ S, Stable S (n + 1) ⥤ Section S n)
      (ρ : ∀ S, curve S (n + 1) ⟶ Φ S ⋙ sectionCurve S n),
      (∀ S (η : Stable S (n + 1)),
        IsForgottenMarkFiberContraction (underlying η)
          (underlying ((Φ S).obj η).right) 0 ((ρ S).app η).left
          (Over.w ((ρ S).app η))) ∧
      ∀ S (η : Stable S (n + 1)),
        let ξδ := (Φ S).obj η
        let G := underlying ξδ.right
        let F := underlying η
        let r : F.curve.total ⟶ G.curve.total := ((ρ S).app η).left
        let δ : S.left ⟶ G.curve.total := ξδ.hom.left
        r ≫ G.map = F.map ∧
        (∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i) ∧
        δ = F.curve.marking 0 ≫ r := by
  intro sY Stable curve Section proj sectionCurve underlying
  haveI : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have hstable : ∀ {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m),
      (stableMapObjectProperty Y.structureMap m).prop (LocallyDiscrete.mk (op S))
        η.obj := by
    intro S m η
    exact (markedStableMapDegreeObjectProperty_prop_iff.mp η.property).2
  have hdegcond : ∀ {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m),
      homologicalDegreeSubstackCondition Y.scheme Y.structureMap m S η.obj β := by
    intro S m η
    rw [homologicalDegreeSubstackCondition_iff]
    exact (markedStableMapDegreeObjectProperty_prop_iff.mp η.property).1
  have hex : ∀ (S : Over (Spec (.of ℂ))) (η : Stable S (n + 1)),
      ∃ (ζ : (stableMapSlicePseudofunctor Y.structureMap n).obj
          (LocallyDiscrete.mk (op S))),
        ∃ (_hζ : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n S
            ζ.obj β)
          (r : (underlying η).curve.total ⟶ ζ.obj.of.obj.curve.total)
          (hbase : r ≫ ζ.obj.of.obj.curve.toBase = (underlying η).curve.toBase)
          (hmap : r ≫ ζ.obj.of.obj.map = (underlying η).map)
          (hmarks : ∀ i : Fin n,
            (underlying η).curve.marking i.succ ≫ r = ζ.obj.of.obj.curve.marking i),
          IsForgottenMarkFiberContraction (underlying η) ζ.obj.of.obj
              ⟨0, Nat.succ_pos n⟩ r hbase ∧
            (∀ (ξ' : (stableMapSlicePseudofunctor Y.structureMap (n + 1)).obj
                (LocallyDiscrete.mk (op S)))
              (_hξ' : homologicalDegreeSubstackCondition Y.scheme Y.structureMap
                (n + 1) S ξ'.obj β)
              (φ : (⟨η.obj, hstable η⟩ :
                  (stableMapSlicePseudofunctor Y.structureMap (n + 1)).obj
                    (LocallyDiscrete.mk (op S))) ⟶ ξ')
              (ζ' : (stableMapSlicePseudofunctor Y.structureMap n).obj
                (LocallyDiscrete.mk (op S)))
              (_hζ' : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n S
                ζ'.obj β)
              (ρ' : ξ'.obj.of.obj.curve.total ⟶ ζ'.obj.of.obj.curve.total)
              (hbase' : ρ' ≫ ζ'.obj.of.obj.curve.toBase =
                ξ'.obj.of.obj.curve.toBase),
              (ρ' ≫ ζ'.obj.of.obj.map = ξ'.obj.of.obj.map) →
              (∀ i : Fin n, ξ'.obj.of.obj.curve.marking i.succ ≫ ρ' =
                ζ'.obj.of.obj.curve.marking i) →
              IsForgottenMarkFiberContraction ξ'.obj.of.obj ζ'.obj.of.obj
                  ⟨0, Nat.succ_pos n⟩ ρ' hbase' →
              ∃! e : ζ ≅ ζ',
                r ≫ e.hom.hom.iso.hom.hom.curve.hom =
                  φ.hom.iso.hom.hom.curve.hom ≫ ρ') := by
    intro S η
    obtain ⟨ζ, hζ, r, hbase, hmap, hmarks, hfiber, _uniqSame, _uniqBase, hunique⟩ :=
      qstab2Part1 Y (n + 1) S ⟨η.obj, hstable η⟩ β (hdegcond η) (Nat.succ_pos n) h
    exact ⟨ζ, hζ, r, hbase, hmap, hmarks, hfiber, hunique⟩
  choose ζ hζ r hbase hmap hmarks hfiber hunique using hex
  have hdeg : ∀ (S : Over (Spec (.of ℂ))) (η : Stable S (n + 1)),
      (degreeStableMapProperty Y n β).prop (LocallyDiscrete.mk (op S))
        (ζ S η).obj := by
    intro S η
    apply markedStableMapDegreeObjectProperty_prop_iff.mpr
    refine ⟨?_, (ζ S η).property⟩
    exact (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap n S
      (ζ S η).obj β).mp (hζ S η)
  have hexE : ∀ (S : Over (Spec (.of ℂ))) {η η' : Stable S (n + 1)}
      (f : η ⟶ η'),
      ∃ e : ζ S η ≅ ζ S η',
        r S η ≫ e.hom.hom.iso.hom.hom.curve.hom =
            f.hom.iso.hom.hom.curve.hom ≫ r S η' ∧
          ∀ e' : ζ S η ≅ ζ S η',
            r S η ≫ e'.hom.hom.iso.hom.hom.curve.hom =
                f.hom.iso.hom.hom.curve.hom ≫ r S η' → e' = e := by
    intro S η η' f
    obtain ⟨e, he, huniq⟩ := hunique S η ⟨η'.obj, hstable η'⟩ (hdegcond η')
      (ObjectProperty.homMk f.hom) (ζ S η') (hζ S η') (r S η') (hbase S η')
      (hmap S η') (hmarks S η') (hfiber S η')
    refine ⟨e, ?_, fun e' he' => huniq e' ?_⟩
    · simpa only [ObjectProperty.homMk_hom] using he
    · simpa only [ObjectProperty.homMk_hom] using he'
  choose emap heq huniqE using hexE
  have hcurve_map : ∀ {S : Over (Spec (.of ℂ))} {m : ℕ} {X X' : Stable S m}
      (g : X ⟶ X'), ((curve S m).map g).left = g.hom.iso.hom.hom.curve.hom := by
    intro S m X X' g
    rfl
  let outObj : ∀ (S : Over (Spec (.of ℂ))), Stable S (n + 1) → Stable S n :=
    fun S η => ⟨(ζ S η).obj, hdeg S η⟩
  let Φ : ∀ S, Stable S (n + 1) ⥤ Section S n := fun S =>
    { obj := fun η => @StructuredArrow.mk _ _ _ _ (Over.mk (𝟙 S.left))
        (outObj S η) (curve S n)
        (Over.homMk ((underlying η).curve.marking 0 ≫ r S η) (by
          show ((underlying η).curve.marking 0 ≫ r S η) ≫
              (ζ S η).obj.of.obj.curve.toBase = 𝟙 S.left
          rw [Category.assoc, hbase S η]
          exact (underlying η).curve.marking_comp_toBase 0))
      map := fun f => StructuredArrow.homMk
        (ObjectProperty.homMk (emap S f).hom.hom) (by
          apply Over.OverMorphism.ext
          show ((underlying _).curve.marking 0 ≫ r S _) ≫
              (emap S f).hom.hom.iso.hom.hom.curve.hom =
            (underlying _).curve.marking 0 ≫ r S _
          calc ((underlying _).curve.marking 0 ≫ r S _) ≫
                (emap S f).hom.hom.iso.hom.hom.curve.hom
              = (underlying _).curve.marking 0 ≫
                  (r S _ ≫ (emap S f).hom.hom.iso.hom.hom.curve.hom) :=
                Category.assoc _ _ _
            _ = (underlying _).curve.marking 0 ≫
                  (f.hom.iso.hom.hom.curve.hom ≫ r S _) := by rw [heq S f]
            _ = ((underlying _).curve.marking 0 ≫
                  f.hom.iso.hom.hom.curve.hom) ≫ r S _ :=
                (Category.assoc _ _ _).symm
            _ = (underlying _).curve.marking 0 ≫ r S _ := by
                rw [f.hom.iso.hom.hom.curve.marking_comp_hom])
      map_id := by
        intro η
        apply StructuredArrow.hom_ext
        show (ObjectProperty.homMk (emap S (𝟙 η)).hom.hom :
            outObj S η ⟶ outObj S η) =
          𝟙 (outObj S η)
        have hid1 : (Iso.refl (ζ S η)).hom.hom.iso.hom.hom.curve.hom =
            𝟙 (ζ S η).obj.of.obj.curve.total := rfl
        have hid2 : (Iso.refl η).hom.hom.iso.hom.hom.curve.hom =
            𝟙 (underlying η).curve.total := rfl
        have heid : emap S (𝟙 η) = Iso.refl (ζ S η) :=
          (huniqE S (𝟙 η) (Iso.refl (ζ S η)) (by
            show r S η ≫ (Iso.refl (ζ S η)).hom.hom.iso.hom.hom.curve.hom =
              (Iso.refl η).hom.hom.iso.hom.hom.curve.hom ≫ r S η
            rw [hid1, hid2, Category.comp_id, Category.id_comp])).symm
        apply ObjectProperty.hom_ext
        show (emap S (𝟙 η)).hom.hom = 𝟙 (ζ S η).obj
        rw [heid]
        rfl
      map_comp := by
        intro η η' η'' f g
        apply StructuredArrow.hom_ext
        show (ObjectProperty.homMk (emap S (f ≫ g)).hom.hom :
            outObj S η ⟶ outObj S η'') =
          (ObjectProperty.homMk (emap S f).hom.hom : outObj S η ⟶ outObj S η') ≫
            (ObjectProperty.homMk (emap S g).hom.hom : outObj S η' ⟶ outObj S η'')
        have key1 : ((emap S f).trans (emap S g)).hom.hom.iso.hom.hom.curve.hom =
            (emap S f).hom.hom.iso.hom.hom.curve.hom ≫
              (emap S g).hom.hom.iso.hom.hom.curve.hom := rfl
        have key2 : (f ≫ g).hom.iso.hom.hom.curve.hom =
            f.hom.iso.hom.hom.curve.hom ≫ g.hom.iso.hom.hom.curve.hom := rfl
        have hcomp : emap S (f ≫ g) = (emap S f).trans (emap S g) :=
          (huniqE S (f ≫ g) ((emap S f).trans (emap S g)) (by
            rw [key1, key2, ← Category.assoc, heq S f, Category.assoc, heq S g,
              Category.assoc])).symm
        rw [hcomp]
        apply ObjectProperty.hom_ext
        show ((emap S f).hom ≫ (emap S g).hom).hom =
          (emap S f).hom.hom ≫ (emap S g).hom.hom
        rfl }
  have hΦmap_right : ∀ (S : Over (Spec (.of ℂ))) {η η' : Stable S (n + 1)}
      (f : η ⟶ η'),
      ((Φ S).map f).right =
        (ObjectProperty.homMk (emap S f).hom.hom : outObj S η ⟶ outObj S η') := by
    intro S η η' f
    rfl
  let ρ : ∀ S, curve S (n + 1) ⟶ Φ S ⋙ sectionCurve S n := fun S =>
    { app := fun η => Over.homMk (r S η) (hbase S η)
      naturality := by
        intro η η' f
        apply Over.OverMorphism.ext
        show ((curve S (n + 1)).map f).left ≫ r S η' =
          r S η ≫ ((curve S n).map ((Φ S).map f).right).left
        rw [hcurve_map, hΦmap_right, hcurve_map]
        simp only [ObjectProperty.homMk_hom]
        exact (heq S f).symm }
  have hΦhom_left : ∀ (S : Over (Spec (.of ℂ))) (η : Stable S (n + 1)),
      ((Φ S).obj η).hom.left = (underlying η).curve.marking 0 ≫ r S η :=
    fun S η => rfl
  have hρapp_left : ∀ (S : Over (Spec (.of ℂ))) (η : Stable S (n + 1)),
      ((ρ S).app η).left = r S η :=
    fun S η => rfl
  refine ⟨Φ, ρ, ?_, ?_⟩
  · intro S η
    exact hfiber S η
  · intro S η
    refine ⟨hmap S η, hmarks S η, ?_⟩
    show ((Φ S).obj η).hom.left =
      (underlying η).curve.marking 0 ≫ ((ρ S).app η).left
    rw [hΦhom_left, hρapp_left]
    exact Eq.refl _

end HodgeAtoms.Stack
