module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- The map of total spaces of an arrow of marked curves is cartesian and preserves the marks. -/
theorem markedCurveTotalMap_cartesian {n : ℕ} {a b : CoGrothendieck (markedCurveStack.{u} n)}
    (f : a ⟶ b) :
    IsPullback (markedCurveTotalMap f) (familyOf a.fiber).space.hom.hom (familyOf b.fiber).space.hom.hom
        (yoneda.map f.base) ∧
      ∀ j, ((familyOf a.fiber).marking j).hom ≫ markedCurveTotalMap f =
        yoneda.map f.base ≫ ((familyOf b.fiber).marking j).hom := by
  haveI := Stack.markedCurveStack_isGroupoid n (op a.base)
  haveI : IsIso f.fiber := inferInstance
  have hcomp : ∀ {T : Scheme.{u}} {P Q R : Family n T} (g : P ⟶ Q) (k : Q ⟶ R),
      (familyHom (g ≫ k)).left.hom =
        (familyHom g).left.hom ≫ (familyHom k).left.hom := by
    intro T P Q R g k
    rw [familyHom_comp, Over.comp_left]
    rfl
  have hleftinv : (familyHom (inv f.fiber)).left.hom ≫ (familyHom f.fiber).left.hom =
      𝟙 (pullback (familyOf b.fiber).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base))) := by
    rw [← hcomp, IsIso.inv_hom_id, familyHom_id, Over.id_left]
    rfl
  refine ⟨?_, ?_⟩
  · refine IsPullback.of_iso (IsPullback.of_hasPullback _ _)
      { hom := (familyHom (inv f.fiber)).left.hom
        inv := (familyHom f.fiber).left.hom
        hom_inv_id := hleftinv
        inv_hom_id := by
          rw [← hcomp, IsIso.hom_inv_id, familyHom_id, Over.id_left]
          rfl }
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id]
      show pullback.fst (familyOf b.fiber).space.hom.hom
          (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)) =
        (familyHom (inv f.fiber)).left.hom ≫
          ((familyHom f.fiber).left.hom ≫
            pullback.fst (familyOf b.fiber).space.hom.hom
              (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)))
      erw [← Category.assoc, hleftinv, Category.id_comp]
    · simp only [Iso.refl_hom, Category.comp_id]
      show pullback.snd (familyOf b.fiber).space.hom.hom
          (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)) =
        (familyHom (inv f.fiber)).left.hom ≫ (familyOf a.fiber).space.hom.hom
      exact (congrArg InducedCategory.Hom.hom
        (Over.w (familyHom (inv f.fiber)))).symm
    · simp
    · simp
  · intro j
    calc ((familyOf a.fiber).marking j).hom ≫ markedCurveTotalMap f
        = ((familyOf a.fiber).marking j).hom ≫ (familyHom f.fiber).left.hom ≫
            pullback.fst (familyOf b.fiber).space.hom.hom
              (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)) :=
          (Category.assoc _ _ _).symm
      _ = ((familyOf (((markedCurveStack.{u} n).map
              f.base.op.toLoc).toFunctor.obj b.fiber)).marking j).hom ≫
            pullback.fst (familyOf b.fiber).space.hom.hom
              (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)) :=
          congrArg (· ≫ pullback.fst (familyOf b.fiber).space.hom.hom
            (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)))
            (familyHom_marking_hom f.fiber j)
      _ = (((familyOf b.fiber).pullback f.base).marking j).hom ≫
            pullback.fst (familyOf b.fiber).space.hom.hom
              (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)) := rfl
      _ = InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base) ≫
            ((familyOf b.fiber).marking j).hom :=
          pullback_marking_fst_hom f.base (familyOf b.fiber) j
      _ = yoneda.map f.base ≫ ((familyOf b.fiber).marking j).hom := by
          rw [AlgSpace.ofScheme_map_hom]

/-- A cartesian map of total spaces that preserves the marks comes from exactly one arrow of marked
curves. -/
theorem markedCurveTotalMap_existsUnique {n : ℕ} {a b : CoGrothendieck (markedCurveStack.{u} n)}
    (t : a.base ⟶ b.base) (θ : (familyOf a.fiber).space.left.obj ⟶ (familyOf b.fiber).space.left.obj)
    (h : IsPullback θ (familyOf a.fiber).space.hom.hom (familyOf b.fiber).space.hom.hom (yoneda.map t))
    (m : ∀ j, ((familyOf a.fiber).marking j).hom ≫ θ = yoneda.map t ≫ ((familyOf b.fiber).marking j).hom) :
    ∃! f : a ⟶ b, f.base = t ∧ markedCurveTotalMap f = θ := by
  let b' : Family n a.base := (((markedCurveStack n).map t.op.toLoc).toFunctor).obj b.fiber
  let θi : (familyOf a.fiber).space.left.obj ≅ (familyOf b').space.left.obj := h.isoPullback
  have h1 : θi.hom ≫ pullback.fst (familyOf b.fiber).space.hom.hom (yoneda.map t) = θ :=
    h.isoPullback_hom_fst
  have h2 : θi.hom ≫ (familyOf b').space.hom.hom = (familyOf a.fiber).space.hom.hom :=
    h.isoPullback_hom_snd
  have hm3 (j : Fin n) : ((familyOf a.fiber).marking j).hom ≫ θi.hom =
      ((familyOf b').marking j).hom := by
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg _ h1).trans
        ((m j).trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg _ h2).trans
        ((congrArg InducedCategory.Hom.hom ((familyOf a.fiber).marking_comp_hom j)).trans
          (pullback.lift_snd _ _ _).symm))
  let Φ : familyOf a.fiber ≅ familyOf b' :=
    { hom := MarkedCurveFamily.homMk θi.hom h2 hm3
      inv := MarkedCurveFamily.homMk θi.inv h.isoPullback_inv_snd (fun j => by
        apply (cancel_mono θi.hom).mp
        rw [Category.assoc, θi.inv_hom_id, Category.comp_id]
        exact (hm3 j).symm)
      hom_inv_id := by
        apply MarkedCurveFamily.hom_ext
        rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom]
        exact θi.hom_inv_id
      inv_hom_id := by
        apply MarkedCurveFamily.hom_ext
        rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom]
        exact θi.inv_hom_id }
  let Xa : (markedCurveFamilies n).obj ⟨op a.base⟩ := (ShrinkHoms.inverse _).obj a.fiber
  let Xb : (markedCurveFamilies n).obj ⟨op a.base⟩ := (ShrinkHoms.inverse _).obj b'
  let ψ : a.fiber ⟶ b' := (ShrinkHoms.functor _).map
    (ObjectProperty.homMk (X := Xa) (Y := Xb) (CoreHom.mk Φ))
  have hψ : (ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op a.base⟩)).map ψ =
      ObjectProperty.homMk (X := Xa) (Y := Xb) (CoreHom.mk Φ) :=
    shrinkHoms_inverse_map_functor_map _
  have hfam : (familyHom ψ).left.hom = θi.hom :=
    congrArg (fun φ => (φ.hom.iso.hom.1).left.hom) hψ
  have htot : markedCurveTotalMap (⟨t, ψ⟩ : a ⟶ b) = θ :=
    (congrArg (· ≫ pullback.fst (familyOf b.fiber).space.hom.hom (yoneda.map t)) hfam).trans h1
  refine ⟨⟨t, ψ⟩, ⟨rfl, htot⟩, ?_⟩
  intro f' hf'
  obtain ⟨tf, φf⟩ := f'
  have heq : tf = t := hf'.1
  subst tf
  have hf1 : (familyHom φf).left.hom ≫
      pullback.fst (familyOf b.fiber).space.hom.hom (yoneda.map t) = θ := hf'.2
  have hf2 : (familyHom φf).left.hom ≫ (familyOf b').space.hom.hom =
      (familyOf a.fiber).space.hom.hom :=
    congrArg InducedCategory.Hom.hom (Over.w (familyHom φf))
  have hleft : (familyHom φf).left.hom = (familyHom ψ).left.hom := by
    rw [hfam]
    refine pullback.hom_ext ?_ ?_
    · exact hf1.trans h1.symm
    · exact hf2.trans h2.symm
  have hφ : φf = ψ := (equivShrink _).symm.injective
    (ObjectProperty.hom_ext _ (Core.hom_ext (MarkedCurveFamily.hom_ext hleft)))
  rw [hφ]

end HodgeAtoms
