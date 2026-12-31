module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u

set_option cleanup.letToHave false in
/-- A comparison of two different charts over a common presheaf remains over
that presheaf on any further refinement. -/
theorem expansionPullHom_over {n : ℕ} {S S' T U : Scheme.{u}}
    {X : Family n S} {Y : Family n S'} {Z : Scheme.{u}ᵒᵖ ⥤ Type u}
    (r : (familyOf X).space.left.obj ⟶ Z) (c : (familyOf Y).space.left.obj ⟶ Z)
    (g : T ⟶ S) (g' : T ⟶ S') (h : U ⟶ T) (k : U ⟶ S) (k' : U ⟶ S')
    (e : h ≫ g = k) (e' : h ≫ g' = k')
    (a : ((markedCurveStack n).map g.op.toLoc).toFunctor.obj X ⟶
      ((markedCurveStack n).map g'.op.toLoc).toFunctor.obj Y)
    (ha : (familyHom a).left.hom ≫ pullback.fst (familyOf Y).space.hom.hom (yoneda.map g') ≫ c =
      pullback.fst (familyOf X).space.hom.hom (yoneda.map g) ≫ r) :
    (familyHom (pullHom (F := markedCurveStack n) (M₁ := X) (M₂ := Y) a h k k' e e')).left.hom ≫
        pullback.fst (familyOf Y).space.hom.hom (yoneda.map k') ≫ c =
      pullback.fst (familyOf X).space.hom.hom (yoneda.map k) ≫ r := by
  have he : g.op.toLoc ≫ h.op.toLoc = k.op.toLoc := by subst k; rfl
  have he' : g'.op.toLoc ≫ h.op.toLoc = k'.op.toLoc := by subst k'; rfl
  have hy := familyHom_mapCompHom_fst n g' h k' e' he' Y
  have hx := familyHom_mapCompHom_fst n g h k e he X
  have hg := familyHom_restrict_fst n h a
  -- Expand pullHom with the pseudofunctor still abstract. Only the functoriality
  -- of total-space maps and the projection equations enter this calculation.
  have step (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u+1})
      (A : F.obj ⟨op S⟩) (B : F.obj ⟨op S'⟩)
      (d : (F.map g.op.toLoc).toFunctor.obj A ⟶ (F.map g'.op.toLoc).toFunctor.obj B)
      (obj : F.obj ⟨op U⟩ → (Scheme.{u}ᵒᵖ ⥤ Type u))
      (map : ∀ {I J : F.obj ⟨op U⟩}, (I ⟶ J) → (obj I ⟶ obj J))
      (comp : ∀ {I J K : F.obj ⟨op U⟩} (i : I ⟶ J) (j : J ⟶ K),
        map (i ≫ j) = map i ≫ map j)
      (id : ∀ I, map (𝟙 I) = 𝟙 (obj I))
      {P Q V W : Scheme.{u}ᵒᵖ ⥤ Type u}
      (x : obj ((F.map k.op.toLoc).toFunctor.obj A) ⟶ V)
      (y : obj ((F.map k'.op.toLoc).toFunctor.obj B) ⟶ W)
      (s : obj ((F.map h.op.toLoc).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj A)) ⟶ P)
      (t : obj ((F.map h.op.toLoc).toFunctor.obj ((F.map g'.op.toLoc).toFunctor.obj B)) ⟶ Q)
      (p : P ⟶ V) (q : Q ⟶ W) (f : P ⟶ Q)
      (r' : V ⟶ Z) (c' : W ⟶ Z)
      (hi : map ((F.mapComp' g.op.toLoc h.op.toLoc k.op.toLoc he).hom.toNatTrans.app A) ≫
        s ≫ p = x)
      (hl : map ((F.mapComp' g'.op.toLoc h.op.toLoc k'.op.toLoc he').hom.toNatTrans.app B) ≫
        t ≫ q = y)
      (hm : map ((F.map h.op.toLoc).toFunctor.map d) ≫ t = s ≫ f)
      (hf : f ≫ q ≫ c' = p ≫ r') :
      map (pullHom d h k k' e e') ≫ y ≫ c' = x ≫ r' := by
    let iso := F.mapComp' g'.op.toLoc h.op.toLoc k'.op.toLoc he'
    have hj : map (iso.inv.toNatTrans.app B) ≫ y = t ≫ q := by
      rw [← hl, ← Category.assoc, ← comp, Cat.Hom.inv_hom_id_toNatTrans_app, id,
        Category.id_comp]
    unfold pullHom
    rw [comp, comp ((F.map h.op.toLoc).toFunctor.map d),
      Category.assoc, Category.assoc, ← Category.assoc (map (iso.inv.toNatTrans.app B)), hj,
      Category.assoc, ← Category.assoc (map ((F.map h.op.toLoc).toFunctor.map d)), hm,
      Category.assoc, hf, ← hi, Category.assoc, Category.assoc]
  exact step (markedCurveStack n) X Y a
    (fun I => (familyOf I).space.left.obj) (fun m => (familyHom m).left.hom)
    (fun i j => familyHom_comp_left_hom_aux i j) familyHom_id_left_hom_aux
    _ _ _ _ _ _ _ r c hx hy hg ha

end HodgeAtoms.Stack
