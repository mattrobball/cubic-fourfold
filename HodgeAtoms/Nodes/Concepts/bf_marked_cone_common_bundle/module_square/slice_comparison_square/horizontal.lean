module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.point
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_square
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe w
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Restrict a point to each test over its base, ignoring the source section. -/
noncomputable def markedSliceValue (U : C) (X : Sheaf J (Type w)) (p : X.obj.obj (op U))
    (Y : Sheaf (J.over U) (Type w)) : Y ⟶ (J.overPullback (Type w) U).obj X :=
  ObjectProperty.homMk
    { app := fun A => ↾fun _ => X.obj.map A.unop.hom.op p
      naturality := by
        intro A B f
        ext x
        change X.obj.map B.unop.hom.op p =
          X.obj.map f.unop.left.op (X.obj.map A.unop.hom.op p)
        rw [← ConcreteCategory.comp_apply, ← X.obj.map_comp, ← op_comp, Over.w] }

theorem markedSliceValue_comp (U : C) (X : Sheaf J (Type w)) (p : X.obj.obj (op U))
    {Y Z : Sheaf (J.over U) (Type w)} (l : Z ⟶ Y) :
    l ≫ markedSliceValue U X p Y = markedSliceValue U X p Z := by
  apply Sheaf.hom_ext
  ext A x
  rfl

theorem markedSliceValue_map (U : C) {X X' : Sheaf J (Type w)} (p : X.obj.obj (op U))
    (Y : Sheaf (J.over U) (Type w)) (k : X ⟶ X') :
    markedSliceValue U X p Y ≫ (J.overPullback (Type w) U).map k =
      markedSliceValue U X' (k.hom.app (op U) p) Y := by
  apply Sheaf.hom_ext
  ext A x
  exact ConcreteCategory.congr_hom (k.hom.naturality A.unop.hom.op) p

set_option backward.isDefEq.respectTransparency false in
theorem markedSliceTautological (U : C) (A : Over U) (x : (⊤_ (Sheaf (J.over U) (Type w))).obj.obj (op A)) :
    (markedSliceValue U ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
      (((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U))
      (⊤_ _)).hom.app (op A) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op A.left) A.hom := by
  have h := ConcreteCategory.congr_hom
    (((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).naturality A.hom.op) (𝟙 U)
  refine h.symm.trans ?_
  exact congrArg (fun y => ((sheafificationAdjunction J (Type w)).unit.app
    (yoneda.obj U)).app (op A.left) y) (Category.comp_id A.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing a section along the horizontal slice equivalence amounts to pulling the point
back along the chosen chart isomorphism and applying the inverse comparison. -/
@[blueprint "HodgeAtoms.Stack.markedSliceHorizontal"]
theorem markedSliceHorizontal {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (F : D ⥤ C) [F.IsContinuous K J] {x : D} {z : C} (j : F.obj x ≅ z)
    (f : RingedToposMorphism R S) (r : RingedToposMorphism R (R.over z))
    (s : RingedToposMorphism S (S.over x)) (g : RingedToposMorphism (R.over z) (S.over x))
    (e : f.geometric.L ≅ F.sheafPushforwardContinuous (Type w) K J)
    (u : r.geometric.L ≅ J.overPullback (Type w) z)
    (v : s.geometric.L ≅ K.overPullback (Type w) x) :
    let G := Over.post (X := x) F ⋙ Over.map j.hom
    ∀ [G.IsContinuous (K.over x) (J.over z)] (b : g.geometric.L ≅ G.sheafPushforwardContinuous (Type w) (K.over x) (J.over z))
      (i : RingedToposMorphism.Iso (f.comp s) (r.comp g)),
    (∀ X, i.toGeometricIso.alpha.hom.app X ≫ b.hom.app (r.geometric.L.obj X) ≫
        (G.sheafPushforwardContinuous (Type w) (K.over x) (J.over z)).map (u.hom.app X) =
      v.hom.app (f.geometric.L.obj X) ≫ (K.overPullback (Type w) x).map (e.hom.app X)) →
    ∀ (X : Sheaf J (Type w)) (p : X.obj.obj (op z)) (Y : Sheaf (J.over z) (Type w)),
      g.geometric.L.map (markedSliceValue z X p Y ≫ u.inv.app X) ≫
        i.toGeometricIso.alpha.inv.app X =
      markedSliceValue x (f.geometric.L.obj X)
        ((e.inv.app X).hom.app (op x) (X.obj.map j.hom.op p)) (g.geometric.L.obj Y) ≫
          v.inv.app (f.geometric.L.obj X) := by
  intro G _ b i hi X p Y
  let H := G.sheafPushforwardContinuous (Type w) (K.over x) (J.over z)
  let L := K.overPullback (Type w) x
  let t := markedSliceValue z X p Y
  let p' := (e.inv.app X).hom.app (op x) (X.obj.map j.hom.op p)
  let t' := markedSliceValue x (f.geometric.L.obj X) p' (g.geometric.L.obj Y)
  have h : b.hom.app Y ≫ H.map t = t' ≫ L.map (e.hom.app X) := by
    have he : (e.hom.app X).hom.app (op x) p' = X.obj.map j.hom.op p := by
      exact ConcreteCategory.congr_hom
        (congrArg (fun l => l.hom.app (op x)) (e.inv_hom_id_app X)) _
    unfold t' L
    rw [markedSliceValue_map, he]
    apply Sheaf.hom_ext
    ext A y
    change X.obj.map (F.map A.unop.hom ≫ j.hom).op p =
      X.obj.map (F.map A.unop.hom).op (X.obj.map j.hom.op p)
    rw [op_comp, X.obj.map_comp, ConcreteCategory.comp_apply]
  apply (cancel_mono (i.toGeometricIso.alpha.hom.app X)).mp
  erw [Category.assoc, i.toGeometricIso.alpha.inv_hom_id_app, Category.comp_id]
  apply (cancel_mono (b.hom.app (r.geometric.L.obj X))).mp
  erw [b.hom.naturality]
  apply (cancel_mono (H.map (u.hom.app X))).mp
  erw [Category.assoc, ← H.map_comp, Category.assoc, u.inv_hom_id_app, Category.comp_id]
  erw [Category.assoc, Category.assoc, Category.assoc]
  erw [hi, ← Category.assoc (v.inv.app _), v.inv_hom_id_app, Category.id_comp]
  exact h
end HodgeAtoms.Stack
