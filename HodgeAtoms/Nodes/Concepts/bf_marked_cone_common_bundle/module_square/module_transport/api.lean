module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_scalar
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_ring
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.module_restriction.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction
public section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
variable {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

set_option backward.isDefEq.respectTransparency false in
/-- For a normalized restriction square orient the module comparison
from restriction followed by reindexing to reindexing followed by restriction. -/
theorem markedModuleRestrictionTransport (F : D ⥤ C) [F.IsContinuous K J] {x : D} {z : C}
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
    ∀ (ρ : modulePullback R (R.over z) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) z)
      (σ : modulePullback S (S.over x) s ≅ SheafOfModules.overFunctor (ringCatSheaf S) x),
    isNormalizedSliceRestriction R z r u ρ → isNormalizedSliceRestriction S x s v σ →
    ∀ (i : RingedToposMorphism.Iso (f.comp s) (r.comp g)),
    (∀ X, i.toGeometricIso.alpha.hom.app X ≫ b.hom.app (r.geometric.L.obj X) ≫
        (G.sheafPushforwardContinuous (Type (u+1)) (K.over x) (J.over z)).map (u.hom.app X) =
      v.hom.app (f.geometric.L.obj X) ≫ (K.overPullback (Type (u+1)) x).map (e.hom.app X)) →
    let aslice : G.op ⋙ (R.over z).obj ≅ (S.over x).obj :=
      Functor.isoWhiskerLeft (Over.forget x).op a
    let H := SheafOfModules.pushforward.{u+1} (F := F) (R := ringCatSheaf R) (S := ringCatSheaf S)
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{u+1})⟩
    let L := SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) z
    let L' := SheafOfModules.overFunctor.{u+1} (ringCatSheaf S) x
    let P := SheafOfModules.pushforward.{u+1} (F := G) (R := ringCatSheaf (R.over z))
      (S := ringCatSheaf (S.over x)) ⟨Functor.whiskerRight aslice.inv (forget₂ CommRingCat RingCat.{u+1})⟩
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let W := SheafOfModules.toSheaf (ringCatSheaf (R.over z)) ⋙
      sheafCompose (J.over z) (forget AddCommGrpCat.{u+1})
    ∀ (β : modulePullback R S f ≅ H)
      (γ : modulePullback (R.over z) (S.over x) g ≅ P)
      (j₀ : H ⋙ L' ≅ L ⋙ P),
      (∀ M (V : Over x) m, (j₀.hom.app M).val.app (op V) m = m) →
      (∀ M, HEq (modulePullbackMateOnTypes f M (H.obj M) (β.hom.app M))
        (f.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M)))) →
      (∀ M, HEq (modulePullbackMateOnTypes g M (P.obj M) (γ.hom.app M))
        (g.geometric.adj.homEquiv (W.obj M) _ (b.hom.app (W.obj M)))) →
      let τ := (modulePullbackCompIso r g).inv ≫ (modulePullbackTwoIso i).inv ≫
        (modulePullbackCompIso f s).hom
      ∀ M, τ.app M ≫ σ.hom.app _ ≫ L'.map (β.hom.app M) =
        γ.hom.app _ ≫ P.map (ρ.hom.app M) ≫ j₀.inv.app M := by
  intro G hG b ρ σ hr hs i hi aslice H L L' P U W β γ j₀ hj hβ hγ τ M
  have h := markedModuleRestrictionSquare F j a f r s g e u v b ρ σ hr hs i hi
    β γ j₀ hj hβ hγ M
  dsimp only [τ, NatTrans.comp_app]
  rw [← cancel_mono (j₀.hom.app M)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id, ← σ.hom.naturality_assoc, ← γ.hom.naturality, ← h,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
