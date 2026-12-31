module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_scalar
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_ring
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.module_restriction.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.normalized_restriction.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.module_transport.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.restriction_adj.api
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
theorem markedNormalizedReindexSquare (F : D ⥤ C) [F.IsContinuous K J] {x : D} {z : C}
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

      (∀ (adj : modulePullback R S f ⊣ moduleDirectImage f),
        adj = modulePullbackDirectImageAdjunction R S f → ∀ M,
        HEq (U.map (adj.homEquiv M (H.obj M) (β.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying f)).hom.app (H.obj M))
          (f.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M)))) →
      (∀ (adj : modulePullback (R.over z) (S.over x) g ⊣ moduleDirectImage g),
        adj = modulePullbackDirectImageAdjunction _ _ g → ∀ M,
        HEq (W.map (adj.homEquiv M (P.obj M) (γ.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying g)).hom.app (P.obj M))
          (g.geometric.adj.homEquiv (W.obj M) _ (b.hom.app (W.obj M)))) →
      (∀ V y, f.structureMap.hom.app V y =
        a.hom.app V ((e.hom.app ((sheafCompose J (forget CommRingCat.{u+1})).obj R)).hom.app V y)) →
      (∀ V y, g.structureMap.hom.app V y = aslice.hom.app V
        ((b.hom.app ((sheafCompose (J.over z) (forget CommRingCat.{u+1})).obj (R.over z))).hom.app V y)) →
    ∃ (i : RingedToposMorphism.Iso (f.comp s) (r.comp g)),
    (∀ X, i.toGeometricIso.alpha.hom.app X ≫ b.hom.app (r.geometric.L.obj X) ≫
        (G.sheafPushforwardContinuous (Type (u+1)) (K.over x) (J.over z)).map (u.hom.app X) =
      v.hom.app (f.geometric.L.obj X) ≫ (K.overPullback (Type (u+1)) x).map (e.hom.app X)) ∧
      let τ := (modulePullbackCompIso r g).inv ≫ (modulePullbackTwoIso i).inv ≫
        (modulePullbackCompIso f s).hom
      ∀ M, τ.app M ≫ σ.hom.app _ ≫ L'.map (β.hom.app M) =
        γ.hom.app _ ≫ P.map (ρ.hom.app M) ≫ j₀.inv.app M := by
  intro G hG b ρ σ hr hs aslice H L L' P U W β γ j₀ hj hβ hγ hf hg
  obtain ⟨i, hi⟩ := markedNormalizedRestrictionSquare F j a f r s g e u v b hf ρ σ hr hs hg
  exact ⟨i, hi, markedModuleRestrictionTransport F j a f r s g e u v b ρ σ hr hs i hi β γ j₀ hj
    (markedRestrictionAdjunction F a f e β hβ)
    (markedRestrictionAdjunction (R := R.over z) (S := S.over x) G aslice g b γ hγ)⟩

end HodgeAtoms.Stack
