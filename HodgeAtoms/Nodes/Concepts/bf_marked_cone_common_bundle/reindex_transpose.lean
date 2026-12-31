module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.direct_whisker
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.reindex_direct
import TauCeti.CategoryTheory.ConcreteCategory.Basic

public section
open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- A normalized ringed reindexing evaluates the transpose of its
structure map by transport of sections along the chart comparison. -/
theorem markedReindexTranspose
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    (F : D ⥤ C) [F.IsContinuous K J]
    [(F.sheafPushforwardContinuous (Type w) K J).IsEquivalence]
    (e : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type w) K J)
    (a : F.op ⋙ R.obj ≅ S.obj)
    (ha : ∀ V z, φ.structureMap.hom.app V z =
        a.hom.app V ((e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V z))
    {E : Type*} [Category* E] (p : E ⥤ C) (q : E ⥤ D) (j : q ⋙ F ≅ p)
    (hj : ∀ x, ∃ h : R.obj.obj (op (p.obj x)) = S.obj.obj (op (q.obj x)),
      R.obj.map (j.hom.app x).op ≫ a.hom.app (op (q.obj x)) = eqToHom h) :
    let U := sheafCompose J (forget CommRingCat.{w})
    let V := sheafCompose K (forget CommRingCat.{w})
    let b := φ.geometric.adj.homEquiv (U.obj R) (V.obj S) (V.map φ.structureMap)
    ∃ d : φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op,
      ∀ x z, HEq ((d.hom.app (V.obj S)).app x (b.hom.app (p.op.obj x) z)) z := by
  intro U V b
  obtain ⟨d,hd⟩ := markedReindexDirect φ.geometric F e
  obtain ⟨l,hl⟩ := markedDirectWhisker φ.geometric F (𝟭 D) d q
  obtain ⟨t,ht⟩ := markedDirectIso φ.geometric (q ⋙ F) q l j
  refine ⟨t,fun x z => ?_⟩
  let y := q.op.obj x
  let v := R.obj.map (j.hom.app x.unop).op z
  have hnat := NatTrans.naturality_apply b.hom (j.hom.app x.unop).op z
  erw [ht, hl, ← hnat]
  have h1 := hd (U.obj R) (V.obj S) (V.map φ.structureMap) y v
  have h2 : (e.hom.app (U.obj R)).hom.app y ((e.inv.app (U.obj R)).hom.app y v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f : (F.sheafPushforwardContinuous (Type w) K J).obj (U.obj R) ⟶
        (F.sheafPushforwardContinuous (Type w) K J).obj (U.obj R) => f.hom)
        (e.inv_hom_id_app (U.obj R))) y) v
  obtain ⟨h,hj'⟩ := hj x.unop
  refine HEq.trans (heq_of_eq h1) ?_
  change HEq (φ.structureMap.hom.app y ((e.inv.app (U.obj R)).hom.app y v)) z
  rw [ha,h2]
  exact HEq.trans (heq_of_eq (ConcreteCategory.congr_hom hj' z)) (TauCeti.eqToHom_apply_heq h z)

end HodgeAtoms.Stack
