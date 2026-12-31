module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.horizontal
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.horizontal
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe u
variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R : Sheaf J CommRingCat.{u + 1}) (T : Sheaf K CommRingCat.{u + 1})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (eEt : rEt.geometric.L ≅ J.overPullback (Type (u + 1)) U)
  (eFl : rFl.geometric.L ≅ K.overPullback (Type (u + 1)) V)


set_option quotPrecheck false
local notation "rep(" J "," B ")" => (presheafToSheaf J (Type _)).obj (yoneda.obj B)
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "δ(" J "," U ")" =>
  (((sheafificationAdjunction J (Type _)).unit.app (yoneda.obj U)).app (op U) (𝟙 U))
local notation "sec(" U "," X "," p "," e "," Y ")" =>
  (markedSliceValue U X p Y ≫ (e).inv.app X)

set_option backward.isDefEq.respectTransparency false in
theorem markedSliceSectionMap (X X' : Sheaf J (Type (u+1))) (p : X.obj.obj (op U))
    (Y : Sheaf (J.over U) (Type (u+1))) (k : X ⟶ X') :
    sec(U,X,p,eEt,Y) ≫ rEt.geometric.L.map k =
      sec(U,X',k.hom.app (op U) p,eEt,Y) := by
  rw [Category.assoc, ← eEt.inv.naturality, ← Category.assoc, markedSliceValue_map]

set_option backward.isDefEq.respectTransparency false in
theorem markedSliceVertical (B : Over U)
    (P : (v.geometric.L.obj rep(J,U)).obj.obj (op V))
    (hp : ∀ W : Over V, ∃ (p : (v.geometric.L.obj rep(J,B.left)).obj.obj (op W.left))
        (q : (vSlice.geometric.L.obj rep(J.over U,B)).obj.obj (op W)),
      (v.geometric.L.map ((presheafToSheaf J (Type (u+1))).map (yoneda.map B.hom))).hom.app (op W.left) p =
        (v.geometric.L.obj rep(J,U)).obj.map W.hom.op P ∧
      ChartPointsMatch U V R T v rEt rFl vSlice square eEt eFl (B := B) (W := W) p q)
    (Y : Sheaf (J.over U) (Type (u+1))) :
    vSlice.geometric.L.map sec(U,rep(J,U),δ(J,U),eEt,Y) ≫
      square.toGeometricIso.alpha.hom.app rep(J,U) =
    sec(V,v.geometric.L.obj rep(J,U),P,eFl,vSlice.geometric.L.obj Y) := by
  let t := markedSliceValue U rep(J,U) δ(J,U) (⊤_ _)
  have h : vSlice.geometric.L.map (t ≫ eEt.inv.app rep(J,U)) ≫
      square.toGeometricIso.alpha.hom.app rep(J,U) ≫ eFl.hom.app (v.geometric.L.obj rep(J,U)) =
      markedSliceValue V (v.geometric.L.obj rep(J,U)) P (vSlice.geometric.L.obj (⊤_ _)) := by
    apply Sheaf.hom_ext
    ext W x
    exact markedSliceSectionImage U V R T v rEt rFl vSlice square eEt eFl B P hp t
      (markedSliceTautological U) W.unop x
  have hy : markedSliceValue U rep(J,U) δ(J,U) Y = terminal.from Y ≫ t :=
    (markedSliceValue_comp U _ _ (terminal.from Y)).symm
  apply (cancel_mono (eFl.hom.app (v.geometric.L.obj rep(J,U)))).mp
  rw [hy, Category.assoc (terminal.from Y), Functor.map_comp]
  erw [Category.assoc, Category.assoc, h, markedSliceValue_comp, Category.assoc,
    eFl.inv_hom_id_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem markedSliceLift
    [HasSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (ρ : modulePullback R (R.over U) rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (hn : isNormalizedSliceRestriction R U rEt eEt ρ)
    (f g : RingedToposMorphism (R.over U) T)
    (a : RingedToposMorphism.Iso (rEt.comp f) (rEt.comp g))
    (eT : f.geometric.L.obj (⊤_ _) ≅ g.geometric.L.obj (⊤_ _))
    (ha : f.geometric.L.map sec(U,rep(J,U),δ(J,U),eEt,⊤_ _) ≫
      a.toGeometricIso.alpha.hom.app rep(J,U) =
      eT.hom ≫ g.geometric.L.map sec(U,rep(J,U),δ(J,U),eEt,⊤_ _)) :
    ∃ b : RingedToposMorphism.Iso f g, ∀ X, b.toGeometricIso.alpha.hom.app (rEt.geometric.L.obj X) =
      a.toGeometricIso.alpha.hom.app X := by
  let t := markedSliceValue U rep(J,U) δ(J,U) (⊤_ _)
  refine markedSliceRinged R U rEt eEt ρ hn f g a t (markedSliceTautological U) eT ?_
  change f.geometric.L.map t ≫ f.geometric.L.map (eEt.inv.app rep(J,U)) ≫
    a.toGeometricIso.alpha.hom.app rep(J,U) ≫ g.geometric.L.map (eEt.hom.app rep(J,U)) = _
  erw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, ha, Category.assoc,
    ← Functor.map_comp, Category.assoc, eEt.inv_hom_id_app, Category.comp_id]
end HodgeAtoms.Stack
