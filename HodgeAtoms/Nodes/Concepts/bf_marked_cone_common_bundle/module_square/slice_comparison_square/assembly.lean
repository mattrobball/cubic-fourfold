module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.cube
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.paste
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.horizontal.api
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe u
set_option quotPrecheck false
local notation "rep(" J "," B ")" => (presheafToSheaf J (Type _)).obj (yoneda.obj B)
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "δ(" J "," U ")" =>
  (((sheafificationAdjunction J (Type _)).unit.app (yoneda.obj U)).app (op U) (𝟙 U))

attribute [local instance] _root_.Child1
set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.Stack.markedSliceDerivedComparison"]
theorem markedSliceDerivedComparison
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {C' D' : Type (u+1)} [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {U : C} {V : D} {U' : C'} {V' : D'}
    {R : Sheaf J CommRingCat.{u+1}} {T : Sheaf K CommRingCat.{u+1}}
    {R' : Sheaf J' CommRingCat.{u+1}} {T' : Sheaf K' CommRingCat.{u+1}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T.over V)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R'.over U')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T'.over V')))]
    (v : RingedToposMorphism R T) (v' : RingedToposMorphism R' T')
    (f : RingedToposMorphism R R') (φ : RingedToposMorphism T T')
    (s : RingedToposMorphism.Iso (f.comp v') (v.comp φ))
    (r : RingedToposMorphism R (R.over U)) (r' : RingedToposMorphism R' (R'.over U'))
    (l : RingedToposMorphism T (T.over V)) (l' : RingedToposMorphism T' (T'.over V'))
    (e : r.geometric.L ≅ J.overPullback (Type (u+1)) U)
    (e' : r'.geometric.L ≅ J'.overPullback (Type (u+1)) U')
    (d : l.geometric.L ≅ K.overPullback (Type (u+1)) V)
    (d' : l'.geometric.L ≅ K'.overPullback (Type (u+1)) V')
    (ρ : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (hn : isNormalizedSliceRestriction R U r e ρ)
    (w : RingedToposMorphism (R.over U) (T.over V))
    (w' : RingedToposMorphism (R'.over U') (T'.over V'))
    (h : RingedToposMorphism (R.over U) (R'.over U'))
    (g : RingedToposMorphism (T.over V) (T'.over V'))
    (c : RingedToposMorphism.Iso (r.comp w) (v.comp l))
    (c' : RingedToposMorphism.Iso (r'.comp w') (v'.comp l'))
    (i : RingedToposMorphism.Iso (f.comp r') (r.comp h))
    (j : RingedToposMorphism.Iso (φ.comp l') (l.comp g))
    (B : Over U) (P : (v.geometric.L.obj rep(J,U)).obj.obj (op V))
    (hp : ∀ W : Over V, ∃ (p : (v.geometric.L.obj rep(J,B.left)).obj.obj (op W.left))
        (q : (w.geometric.L.obj rep(J.over U,B)).obj.obj (op W)),
      (v.geometric.L.map ((presheafToSheaf J (Type (u+1))).map (yoneda.map B.hom))).hom.app (op W.left) p =
        (v.geometric.L.obj rep(J,U)).obj.map W.hom.op P ∧
      ChartPointsMatch U V R T v r l w c e d (B := B) (W := W) p q)
    (B' : Over U') (P' : (v'.geometric.L.obj rep(J',U')).obj.obj (op V'))
    (hp' : ∀ W : Over V', ∃ (p : (v'.geometric.L.obj rep(J',B'.left)).obj.obj (op W.left))
        (q : (w'.geometric.L.obj rep(J'.over U',B')).obj.obj (op W)),
      (v'.geometric.L.map ((presheafToSheaf J' (Type (u+1))).map (yoneda.map B'.hom))).hom.app (op W.left) p =
        (v'.geometric.L.obj rep(J',U')).obj.map W.hom.op P' ∧
      ChartPointsMatch U' V' R' T' v' r' l' w' c' e' d' (B := B') (W := W) p q)

    (F : C' ⥤ C) [F.IsContinuous J' J] (a : F.obj U' ≅ U)
    (G : D' ⥤ D) [G.IsContinuous K' K] (b : G.obj V' ≅ V)
    (ε : f.geometric.L ≅ F.sheafPushforwardContinuous (Type (u+1)) J' J)
    (η : φ.geometric.L ≅ G.sheafPushforwardContinuous (Type (u+1)) K' K)
    (hk : ∃ k : rep(J',U') ⟶ f.geometric.L.obj rep(J,U),
      k.hom.app (op U') δ(J',U') =
        (ε.inv.app rep(J,U)).hom.app (op U') ((rep(J,U)).obj.map a.hom.op δ(J,U)) ∧
      (s.toGeometricIso.alpha.hom.app rep(J,U)).hom.app (op V')
        ((v'.geometric.L.map k).hom.app (op V') P') =
        (η.inv.app (v.geometric.L.obj rep(J,U))).hom.app (op V')
          ((v.geometric.L.obj rep(J,U)).obj.map b.hom.op P)) :
    let H := Over.post (X := U') F ⋙ Over.map a.hom
    let L := Over.post (X := V') G ⋙ Over.map b.hom
    ∀ [H.IsContinuous (J'.over U') (J.over U)] [L.IsContinuous (K'.over V') (K.over V)]
      (α : h.geometric.L ≅ H.sheafPushforwardContinuous (Type (u+1)) (J'.over U') (J.over U))
      (β : g.geometric.L ≅ L.sheafPushforwardContinuous (Type (u+1)) (K'.over V') (K.over V)),
    (∀ X, i.toGeometricIso.alpha.hom.app X ≫ α.hom.app (r.geometric.L.obj X) ≫
        (H.sheafPushforwardContinuous (Type (u+1)) (J'.over U') (J.over U)).map (e.hom.app X) =
      e'.hom.app (f.geometric.L.obj X) ≫ (J'.overPullback (Type (u+1)) U').map (ε.hom.app X)) →
    (∀ X, j.toGeometricIso.alpha.hom.app X ≫ β.hom.app (l.geometric.L.obj X) ≫
        (L.sheafPushforwardContinuous (Type (u+1)) (K'.over V') (K.over V)).map (d.hom.app X) =
      d'.hom.app (φ.geometric.L.obj X) ≫ (K'.overPullback (Type (u+1)) V').map (η.hom.app X)) →
    ∃ e : RingedToposMorphism.Iso (w.comp g) (h.comp w'),
    ∀ X : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf R)),
    (ringedToposTotalLeftPullback _ _ g).map
      ((ringedToposDerivedPullbackSquareIso r l v w c).inv.app X) ≫
    (ringedToposDerivedPullbackSquareIso φ g l l' j).hom.app
      ((ringedToposTotalLeftPullback _ _ v).obj X) ≫
    (ringedToposTotalLeftPullback _ _ l').map
      ((ringedToposDerivedPullbackSquareIso f φ v v' s).hom.app X) =
    (ringedToposDerivedPullbackSquareIso w w' h g e).inv.app
      ((ringedToposTotalLeftPullback _ _ r).obj X) ≫
    (ringedToposTotalLeftPullback _ _ w').map
      ((ringedToposDerivedPullbackSquareIso f h r r' i).hom.app X) ≫
    (ringedToposDerivedPullbackSquareIso r' l' v' w' c').inv.app
      ((ringedToposTotalLeftPullback _ _ f).obj X) := by
  intro H L _ _ α β hi hj
  obtain ⟨k,hk₁,hk₂⟩ := hk
  obtain ⟨t,ht⟩ := markedSlicePaste v v' f φ s r r' l l' w w' h g c c' i j
  have hf := markedSliceHorizontal F a f r r' h ε e e' α i hi rep(J,U) δ(J,U)
  have hg := markedSliceHorizontal G b φ l l' g η d d' β j hj (v.geometric.L.obj rep(J,U)) P
  obtain ⟨z,hz⟩ := markedSliceComparisonSquare v v' f φ s r r' l l' e e' d d' ρ hn w w' h g
    c c' i j t ht P P' k
    (markedSliceVertical U V R T v r l w c e d B P hp)
    (markedSliceVertical U' V' R' T' v' r' l' w' c' e' d' B' P' hp')
    (by rw [hk₁]; exact hf) (by rw [hk₂]; exact hg)
  refine ⟨z, markedSliceDerivedCube v v' f φ s r r' l l' w w' h g c c' i j z ?_⟩
  intro X
  rw [hz, ht]
end HodgeAtoms.Stack
