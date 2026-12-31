module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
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

/-- The map of total spaces of an identity arrow is the identity. -/
theorem markedCurveTotalMap_id {n : ℕ} (a : CoGrothendieck (markedCurveStack.{u} n)) :
    markedCurveTotalMap (𝟙 a) = 𝟙 _ := by
  have c := (markedCurveTotalMap_cartesian (𝟙 a)).1
  have : IsIso (yoneda.map (𝟙 a : a ⟶ a).base) := by
    rw [CoGrothendieck.categoryStruct_id_base]
    infer_instance
  have : IsIso (markedCurveTotalMap (𝟙 a)) := c.isIso_fst_of_isIso
  have h := markedCurveTotalMap_comp (𝟙 a) (𝟙 a)
  rw [Category.comp_id] at h
  rw [← cancel_epi (markedCurveTotalMap (𝟙 a)), ← h, Category.comp_id]

/-- The map of total spaces of an arrow in a fibre is the map of families. -/
theorem markedCurveTotalMap_ι {n : ℕ} {T : Scheme.{u}} {X Y : Family n T} (f : X ⟶ Y) :
    markedCurveTotalMap (a := CoGrothendieck.mk T X) (b := CoGrothendieck.mk T Y)
        ((CoGrothendieck.ι (markedCurveStack.{u} n) T).map f) =
      (familyHom f).left.hom := by
  have hι0 : (familyHom (((markedCurveStack.{u} n).mapId ⟨op T⟩).inv.toNatTrans.app Y)).left.hom =
      ((MarkedCurveFamily.pullbackIdIso T n).inv.app (familyOf Y)).1.left.hom := by
    unfold familyHom
    rw [show ((markedCurveStack.{u} n).mapId ⟨op T⟩).inv.toNatTrans.app Y =
        (ShrinkHoms.functor _).map (((markedCurveFamilies.{u} n).mapId ⟨op T⟩).inv.toNatTrans.app
          ⟨⟨familyOf Y⟩, familyOf_genusZero Y⟩) from rfl]
    rw [shrinkHoms_inverse_map_functor_map]
    rfl
  have hι : (familyHom (((markedCurveStack.{u} n).mapId ⟨op T⟩).inv.toNatTrans.app Y)).left.hom ≫
      pullback.fst (familyOf Y).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map (𝟙 T))) =
      𝟙 (familyOf Y).space.left.obj := by
    rw [hι0]
    change pullback.lift (𝟙 _) (familyOf Y).space.hom.hom _ ≫ _ = _
    exact pullback.lift_fst _ _ _
  unfold markedCurveTotalMap
  rw [CoGrothendieck.ι_map_fiber, familyHom_comp]
  change (familyHom f).left.hom ≫
      (familyHom (((markedCurveStack.{u} n).mapId ⟨op T⟩).inv.toNatTrans.app Y)).left.hom ≫
      pullback.fst (familyOf Y).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map (𝟙 T))) = _
  rw [hι, Category.comp_id]

/-- A glued family of marked curves can be replaced by an isomorphic one. -/
theorem OneNodeCurveGlued.exists_transport {T : Scheme.{u}} {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
    {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {A₁ : MarkedCurveFamily T n₁}
    {A₂ : MarkedCurveFamily T n₂} {X X' : Family k T}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ (familyOf X))
    (φ : (CoGrothendieck.mk T X : CoGrothendieck (markedCurveStack.{u} k)) ⟶ CoGrothendieck.mk T X')
    (hφ : φ.base = 𝟙 T) :
    ∃ G' : OneNodeCurveGlued i₁ i₂ e A₁ A₂ (familyOf X'),
      G'.left.left.hom = G.left.left.hom ≫ markedCurveTotalMap φ ∧
        G'.right.left.hom = G.right.left.hom ≫ markedCurveTotalMap φ := by
  obtain ⟨b, fb⟩ := φ
  subst hφ
  have hom_ext : ∀ {a b' : CoGrothendieck (markedCurveStack.{u} k)} {u v : a ⟶ b'},
      u.base = v.base → HEq u.fiber v.fiber → u = v := by
    intro a b' u v hb hf
    obtain ⟨u0, u1⟩ := u
    obtain ⟨v0, v1⟩ := v
    simp only at hb hf
    subst hb
    rw [eq_of_heq hf]
  let α := Cat.Hom.toNatIso ((markedCurveStack.{u} k).mapId ⟨op T⟩)
  let f : X ⟶ X' := fb ≫ α.hom.app X'
  have hcancel : α.hom.app X' ≫ α.inv.app X' = 𝟙 _ := by
    have h := NatTrans.congr_app α.hom_inv_id X'
    simpa using h
  have hφf : (⟨𝟙 T, fb⟩ : (CoGrothendieck.mk T X : CoGrothendieck (markedCurveStack.{u} k)) ⟶
        CoGrothendieck.mk T X') =
      (CoGrothendieck.ι (markedCurveStack.{u} k) T).map f := by
    apply hom_ext
    · simp
    · apply heq_of_eq
      show fb = ((CoGrothendieck.ι (markedCurveStack.{u} k) T).map f).fiber
      rw [CoGrothendieck.ι_map_fiber]
      show fb = f ≫ α.inv.app X'
      calc fb = fb ≫ (α.hom.app X' ≫ α.inv.app X') := by
            erw [hcancel, Category.comp_id]
        _ = (fb ≫ α.hom.app X') ≫ α.inv.app X' := (Category.assoc _ _ _).symm
        _ = f ≫ α.inv.app X' := rfl
  have htotal : markedCurveTotalMap
        (⟨𝟙 T, fb⟩ : (CoGrothendieck.mk T X : CoGrothendieck (markedCurveStack.{u} k)) ⟶
          CoGrothendieck.mk T X') = (familyHom f).left.hom := by
    rw [hφf]
    exact markedCurveTotalMap_ι f
  haveI : IsGroupoid (Family k T) := Stack.markedCurveStack_isGroupoid k (op T)
  have : IsIso f := inferInstance
  have key : ∀ {Y Y' : Family k T} (g : Y ⟶ Y') [IsIso g],
      ((((ShrinkHoms.inverse ((markedCurveFamilies k).obj ⟨op T⟩)).map g).hom.iso.hom) ≫
        (((ShrinkHoms.inverse ((markedCurveFamilies k).obj ⟨op T⟩)).map (inv g)).hom.iso.hom)) =
        𝟙 (familyOf Y) := by
    intro Y Y' g hg
    apply MarkedCurveFamily.hom_ext
    rw [MarkedCurveFamily.comp_left_hom]
    have e : (familyHom g).left.hom ≫ (familyHom (inv g)).left.hom =
        (familyHom (g ≫ inv g)).left.hom := by
      rw [familyHom_comp]
      rfl
    rw [e, IsIso.hom_inv_id, familyHom_id, MarkedCurveFamily.id_left_hom]
    rfl
  refine ⟨OneNodeCurveGlued.transportThird i₁ i₂ e G
    { hom := ((ShrinkHoms.inverse ((markedCurveFamilies k).obj ⟨op T⟩)).map f).hom.iso.hom,
      inv := ((ShrinkHoms.inverse ((markedCurveFamilies k).obj ⟨op T⟩)).map (inv f)).hom.iso.hom,
      hom_inv_id := key f,
      inv_hom_id := by simpa using key (inv f) }, ?_, ?_⟩
  · rw [OneNodeCurveGlued.transportThird_left_hom, htotal]
  · rw [OneNodeCurveGlued.transportThird_right_hom, htotal]

end HodgeAtoms
