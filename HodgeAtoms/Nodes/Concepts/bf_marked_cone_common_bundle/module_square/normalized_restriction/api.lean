module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_scalar
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_ring
public section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
variable {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

set_option backward.isDefEq.respectTransparency false in
/-- A comparison respecting scalars induces a square with normalized slice restrictions,
with the prescribed equation on inverse images. -/
theorem markedNormalizedRestrictionSquare (F : D ⥤ C) [F.IsContinuous K J] {x : D} {z : C}
    [(J.over z).HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify (J.over z) AddCommGrpCat.{u+1}]
    [(J.over z).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [(K.over x).HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify (K.over x) AddCommGrpCat.{u+1}]
    [(K.over x).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (j : F.obj x ≅ z) (a : F.op ⋙ R.obj ≅ S.obj)
    (f : RingedToposMorphism R S) (r : RingedToposMorphism R (R.over z))
    (s : RingedToposMorphism S (S.over x)) (g : RingedToposMorphism (R.over z) (S.over x))
    (e : f.geometric.L ≅ F.sheafPushforwardContinuous (Type (u+1)) K J)
    (u : r.geometric.L ≅ J.overPullback (Type (u+1)) z)
    (v : s.geometric.L ≅ K.overPullback (Type (u+1)) x) :
    let G := Over.post (X := x) F ⋙ Over.map j.hom
    ∀ [G.IsContinuous (K.over x) (J.over z)] (b : g.geometric.L ≅ G.sheafPushforwardContinuous (Type (u+1)) (K.over x) (J.over z)),
    (∀ V y, f.structureMap.hom.app V y =
      a.hom.app V ((e.hom.app ((sheafCompose (J) (forget CommRingCat.{u+1})).obj R)).hom.app V y)) →
    ∀ (ρ : modulePullback R (R.over z) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) z)
      (σ : modulePullback S (S.over x) s ≅ SheafOfModules.overFunctor (ringCatSheaf S) x),
    isNormalizedSliceRestriction R z r u ρ → isNormalizedSliceRestriction S x s v σ →
    (∀ V y, g.structureMap.hom.app V y = a.hom.app ((Over.forget x).op.obj V)
      ((b.hom.app ((sheafCompose (J.over z) (forget CommRingCat.{u+1})).obj (R.over z))).hom.app V y)) →
    ∃ i : RingedToposMorphism.Iso (f.comp s) (r.comp g), ∀ X,
      i.toGeometricIso.alpha.hom.app X ≫ b.hom.app (r.geometric.L.obj X) ≫
        (G.sheafPushforwardContinuous (Type (u+1)) (K.over x) (J.over z)).map (u.hom.app X) =
      v.hom.app (f.geometric.L.obj X) ≫ (K.overPullback (Type (u+1)) x).map (e.hom.app X) := by
  intro G hG b hf ρ σ hr hs hg
  have hr' := markedRestrictionRing R z r u
    (fun W p hp => markedRestrictionScalar R z r u ρ hr p hp)
  have hs' := markedRestrictionRing S x s v
    (fun W p hp => markedRestrictionScalar S x s v σ hs p hp)
  exact markedRestrictionSquare F j a f r s g e u v b hf hr'.2 hs'.2 hg

end HodgeAtoms.Stack
