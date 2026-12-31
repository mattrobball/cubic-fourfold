module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open MarkedCurveSections Limits

set_option backward.isDefEq.respectTransparency false in
/-- The projection comparison can be taken to transport exactly the forgotten section. -/
theorem forgettingFirstSectionEquation
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let M := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∃ θ : d.2.2.1 ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} d.1,
      ∀ (S : Over (Spec (.of ℂ))) (η : M.obj ⟨op S⟩),
      let y := (d.2.2.1.app ⟨op S⟩).toFunctor.obj η
      y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom ≫
        yoneda.map (((θ.hom.as.app ⟨op S⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom) =
      yoneda.map (η.obj.of.obj.curve.marking 0 ≫ d.2.2.2 S η) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro M d
  have spec : (actualStabilizationStableRange Y n β hStable).1 d :=
    (actualStabilizationStableRange Y n β hStable).2.property
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨_, θ, _, _, _, _, _, h, _⟩ := spec
  refine ⟨θ, ?_⟩
  intro S η y
  have e := congrArg yoneda.map (h S η)
  rw [yoneda.map_comp, yoneda.map_preimage, Category.assoc] at e
  exact e

set_option backward.isDefEq.respectTransparency false in
/-- Transport a unique comparison across the chosen source family identification. -/
theorem forgettingFamilyHomTransport {n : ℕ} {T : Scheme.{0}}
    [IsGroupoid (Family n T)] {X Y Z : Family n T} (e : familyOf Z ≅ familyOf X)
    {W : Scheme.{0}ᵒᵖ ⥤ Type}
    (r : (familyOf X).space.left.obj ⟶ W) (c : (familyOf Y).space.left.obj ⟶ W)
    (h : ∃! m : X ⟶ Y, (familyHom m).left.hom ≫ c = r) :
    ∃! m : Z ⟶ Y, (familyHom m).left.hom ≫ c = e.hom.1.left.hom ≫ r := by
  let E := ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op T⟩)
  let χ : E.obj Z ⟶ E.obj X := ObjectProperty.homMk (Core.isoMk e).hom
  let u : Z ⟶ X := (ShrinkHoms.functor _).map χ
  have hu : (familyHom u).left.hom = e.hom.1.left.hom :=
    congrArg (fun t => t.hom.iso.hom.1.left.hom) (Equiv.symm_apply_apply (equivShrink _) χ)
  obtain ⟨m, hm, hm'⟩ := h
  rw [← hu]
  refine ⟨u ≫ m, by dsimp only; rw [familyHom_comp_left_hom, Category.assoc, hm], ?_⟩
  intro m' he
  have hi : (familyHom (inv u)).left.hom ≫ (familyHom u).left.hom = 𝟙 _ := by
    rw [← familyHom_comp_left_hom, IsIso.inv_hom_id, familyHom_id_left_hom_aux]
  have eq := hm' (inv u ≫ m') (by
    dsimp only
    rw [familyHom_comp_left_hom, Category.assoc, he, ← Category.assoc, hi, Category.id_comp])
  rw [← eq, IsIso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness over the contracted family forces naturality for vertical arrows. -/
theorem forgettingInsertionVertical {n : ℕ} {T : Scheme.{0}}
    {X Y X' Y' : Family n T} {W W' : Scheme.{0}ᵒᵖ ⥤ Type}
    (r : (familyOf X).space.left.obj ⟶ W) (c : (familyOf Y).space.left.obj ⟶ W)
    (r' : (familyOf X').space.left.obj ⟶ W') (c' : (familyOf Y').space.left.obj ⟶ W')
    (u : X ⟶ X') (v : Y ≅ Y') (w : W ⟶ W') [Mono w]
    (hu : (familyHom u).left.hom ≫ r' = r ≫ w)
    (hv : (familyHom v.hom).left.hom ≫ c' = c ≫ w)
    (m : X ⟶ Y) (m' : X' ⟶ Y')
    (h : ∀ l : X ⟶ Y, (familyHom l).left.hom ≫ c = r → l = m)
    (h' : (familyHom m').left.hom ≫ c' = r') :
    u ≫ m' = m ≫ v.hom := by
  have hi : (familyHom v.inv).left.hom ≫ (familyHom v.hom).left.hom = 𝟙 _ := by
    rw [← familyHom_comp_left_hom, v.inv_hom_id, familyHom_id_left_hom_aux]
  have eq := h (u ≫ m' ≫ v.inv) (by
    apply (cancel_mono w).mp
    rw [familyHom_comp_left_hom, familyHom_comp_left_hom, Category.assoc, ← hv,
      Category.assoc, Category.assoc, ← Category.assoc (familyHom v.inv).left.hom,
      hi, Category.id_comp, h', hu])
  rw [← eq, Category.assoc, Category.assoc, v.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness over the contracted family forces compatibility with restriction. -/
theorem forgettingInsertionPullback {n : ℕ} {S T : Scheme.{0}} (g : T ⟶ S)
    {X Y : Family n S} {X' Y' : Family n T} {W W' : Scheme.{0}ᵒᵖ ⥤ Type}
    (r : (familyOf X).space.left.obj ⟶ W) (c : (familyOf Y).space.left.obj ⟶ W)
    (r' : (familyOf X').space.left.obj ⟶ W') (c' : (familyOf Y').space.left.obj ⟶ W')
    (w : W' ⟶ W) (q : W' ⟶ yoneda.obj T) (p : W ⟶ yoneda.obj S)
    (hpb : IsPullback w q p (yoneda.map g))
    (hr : r' ≫ q = (familyOf X').space.hom.hom)
    (hc : c' ≫ q = (familyOf Y').space.hom.hom) :
    let D := ((markedCurveStack n).map g.op.toLoc).toFunctor
    ∀ (u : X' ⟶ D.obj X) (v : Y' ≅ D.obj Y),
    (familyHom u).left.hom ≫ pullback.fst (familyOf X).space.hom.hom (yoneda.map g) ≫ r = r' ≫ w →
    (familyHom v.hom).left.hom ≫ pullback.fst (familyOf Y).space.hom.hom (yoneda.map g) ≫ c = c' ≫ w →
    ∀ (m : X ⟶ Y) (m' : X' ⟶ Y'),
    (familyHom m).left.hom ≫ c = r →
    (∀ l : X' ⟶ Y', (familyHom l).left.hom ≫ c' = r' → l = m') →
    u ≫ D.map m = m' ≫ v.hom := by
  intro D u v hu hv m m' h h'
  have hi : (familyHom v.inv).left.hom ≫ (familyHom v.hom).left.hom = 𝟙 _ := by
    rw [← familyHom_comp_left_hom, v.inv_hom_id, familyHom_id_left_hom_aux]
  have eq := h' (u ≫ D.map m ≫ v.inv) (by
    apply hpb.hom_ext
    · rw [familyHom_comp_left_hom, familyHom_comp_left_hom, Category.assoc, ← hv,
        Category.assoc, Category.assoc, ← Category.assoc (familyHom v.inv).left.hom,
        hi, Category.id_comp, ← Category.assoc _ (pullback.fst (familyOf Y).space.hom.hom (yoneda.map g)) c,
        familyHom_restrict_fst n g m, Category.assoc, h, hu]
    · rw [Category.assoc, hc, hr]
      exact congrArg InducedCategory.Hom.hom (familyHom _).w)
  rw [← eq, Category.assoc, Category.assoc, v.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
