module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedTwoMorphism_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section
open CategoryTheory CategoryTheory.Sheaf Opposite
open CategoryTheory.Sheaf.RingedToposMorphism
namespace HodgeAtoms.Stack
universe w
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
theorem markedCompositeSections {E : Type w} [SmallCategory E] {H : GrothendieckTopology E}
    {T : Sheaf H CommRingCat.{w}} (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (G : E ⥤ D) [G.IsContinuous H K] (e : g.geometric.L ≅ G.sheafPushforwardContinuous (Type w) H K)
    (a : G.op ⋙ S.obj ⟶ T.obj)
    (h : ∀ V z, g.structureMap.hom.app V z =
      a.app V ((e.hom.app ((sheafCompose (K) (forget CommRingCat.{w})).obj S)).hom.app V z)) (V : Eᵒᵖ) z :
    (f.comp g).structureMap.hom.app V z = a.app V
      (f.structureMap.hom.app (G.op.obj V)
        ((e.hom.app (f.geometric.L.obj ((sheafCompose (J) (forget CommRingCat.{w})).obj R))).hom.app V z)) := by
  have ht := congrArg (fun k => k.hom.app V z) (ringedComposite_underlyingStructureMap f g)
  have hn := congrArg (fun k => k.hom.app V z) (e.hom.naturality ((sheafCompose (K) (forget CommRingCat.{w})).map f.structureMap))
  refine ht.trans ?_
  exact (h V _).trans (congrArg (a.app V) hn)

set_option backward.isDefEq.respectTransparency false in
theorem markedRestrictionSquare (F : D ⥤ C) [F.IsContinuous K J] {x : D} {z : C}
    (j : F.obj x ≅ z) (a : F.op ⋙ R.obj ≅ S.obj)
    (f : RingedToposMorphism R S) (r : RingedToposMorphism R (R.over z))
    (s : RingedToposMorphism S (S.over x)) (g : RingedToposMorphism (R.over z) (S.over x))
    (e : f.geometric.L ≅ F.sheafPushforwardContinuous (Type w) K J)
    (u : r.geometric.L ≅ J.overPullback (Type w) z)
    (v : s.geometric.L ≅ K.overPullback (Type w) x) :
    let G := Over.post (X := x) F ⋙ Over.map j.hom
    ∀ [G.IsContinuous (K.over x) (J.over z)] (b : g.geometric.L ≅ G.sheafPushforwardContinuous (Type w) (K.over x) (J.over z)),
    (∀ V y, f.structureMap.hom.app V y =
      a.hom.app V ((e.hom.app ((sheafCompose (J) (forget CommRingCat.{w})).obj R)).hom.app V y)) →
    (∀ V y, r.structureMap.hom.app V y = (u.hom.app ((sheafCompose (J) (forget CommRingCat.{w})).obj R)).hom.app V y) →
    (∀ V y, s.structureMap.hom.app V y = (v.hom.app ((sheafCompose (K) (forget CommRingCat.{w})).obj S)).hom.app V y) →
    (∀ V y, g.structureMap.hom.app V y = a.hom.app ((Over.forget x).op.obj V)
      ((b.hom.app ((sheafCompose (J.over z) (forget CommRingCat.{w})).obj (R.over z))).hom.app V y)) →
    ∃ i : RingedToposMorphism.Iso (f.comp s) (r.comp g), ∀ X,
      i.toGeometricIso.alpha.hom.app X ≫ b.hom.app (r.geometric.L.obj X) ≫
        (G.sheafPushforwardContinuous (Type w) (K.over x) (J.over z)).map (u.hom.app X) =
      v.hom.app (f.geometric.L.obj X) ≫ (K.overPullback (Type w) x).map (e.hom.app X) := by
  intro G hG b hf hr hs hg
  let p : (f.comp s).geometric.L ≅ F.sheafPushforwardContinuous (Type w) K J ⋙ K.overPullback (Type w) x :=
    Functor.isoWhiskerLeft f.geometric.L v ≪≫ Functor.isoWhiskerRight e _
  let q : (r.comp g).geometric.L ≅ F.sheafPushforwardContinuous (Type w) K J ⋙ K.overPullback (Type w) x :=
    Functor.isoWhiskerLeft r.geometric.L b ≪≫ Functor.isoWhiskerRight u
      (G.sheafPushforwardContinuous (Type w) (K.over x) (J.over z))
  let i := geometricIsoFromInverseImage (f := (f.comp s).geometric) (g := (r.comp g).geometric) (p ≪≫ q.symm)
  have hi (X) : i.alpha.hom.app X ≫ q.hom.app X = p.hom.app X := by
    rw [show i.alpha = _ from (geometricIsoFromInverseImage_projections
      (f := (f.comp s).geometric) (g := (r.comp g).geometric) (p ≪≫ q.symm)).1]
    simp
  refine ⟨⟨i,?_⟩,hi⟩
  ext V y
  have h₁ := markedCompositeSections f s (Over.forget x) v (𝟙 _) hs V y
  have h₂ := markedCompositeSections r g G b (Functor.whiskerLeft (Over.forget x).op a.hom) hg V
    ((i.alpha.hom.app ((sheafCompose (J) (forget CommRingCat.{w})).obj R)).hom.app V y)
  refine h₂.trans (Eq.trans ?_ h₁.symm)
  dsimp only [Functor.whiskerLeft_app, NatTrans.id_app, CommRingCat.id_apply]
  rw [hr,hf]
  exact congrArg (a.hom.app ((Over.forget x).op.obj V))
    (congrArg (fun k => k.hom.app V y) (hi ((sheafCompose (J) (forget CommRingCat.{w})).obj R)))

end HodgeAtoms.Stack
