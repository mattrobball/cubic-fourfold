module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.presentation_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_lift

/-!
# Maps of sections along a map of arrows

A map from the sections of a quotient torsor to those of another one is taken along a map of
arrows when it is equivariant along the first component and compatible with the second. The target
is then the pushforward of the source, so two targets of maps along the same map of arrows are
isomorphic, compatibly with the maps.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A map of the sections of a quotient torsor over an object of the site is along a map of arrows
when it commutes with restriction, is equivariant along the first component and is compatible with
the second component. -/
@[blueprint "section_map_along"]
structure IsSectionMapAlong {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e) {U : C}
    (x : sliceQuotientObjects J d.left d.right d.hom U)
    (y : sliceQuotientObjects J e.left e.right e.hom U)
    (t : ∀ W : Over U, x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W)) : Prop where
  res : ∀ {W W' : Over U} (g : W' ⟶ W) (p : x.torsor.sheaf.obj.obj (op W)),
    y.torsor.sheaf.obj.map g.op (t W p) = t W' (x.torsor.sheaf.obj.map g.op p)
  smul : ∀ (W : Over U) (a : (d.left.over U).obj.obj (op W)) (p : x.torsor.sheaf.obj.obj (op W)),
    t W (abelianSheafToGrpSheafObjEquiv (d.left.over U) (op W) (Multiplicative.ofAdd a) • p) =
      abelianSheafToGrpSheafObjEquiv (e.left.over U) (op W) (Multiplicative.ofAdd
        (((J.overPullback AddCommGrpCat.{w} U).map sq.left).hom.app (op W) a)) • t W p
  toB : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
    y.toB W (t W p) =
      ((J.overPullback AddCommGrpCat.{w} U).map sq.right).hom.app (op W) (x.toB W p)

namespace IsSectionMapAlong

variable {d e k : Arrow (Sheaf J AddCommGrpCat.{w})} {sq : d ⟶ e} {U : C}
  {x : sliceQuotientObjects J d.left d.right d.hom U}
  {y y' : sliceQuotientObjects J e.left e.right e.hom U}
  {t : ∀ W : Over U, x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W)}

/-- The composite with the action of a morphism of quotient objects. -/
theorem map (ht : IsSectionMapAlong sq x y t) (f : y ⟶ y') :
    IsSectionMapAlong sq x y' (fun W p => f.toIso.hom.hom.hom.app (op W) (t W p)) where
  res g p := (NatTrans.naturality_apply f.toIso.hom.hom.hom g.op (t _ p)).symm.trans
    (congrArg _ (ht.res g p))
  smul W a p := (congrArg _ (ht.smul W a p)).trans (f.toIso.hom.map_smul (op W) _ _)
  toB W p := (f.compatible W (t W p)).trans (ht.toB W p)

/-- Composites are taken along composites. -/
theorem comp {z : sliceQuotientObjects J k.left k.right k.hom U} {sq' : e ⟶ k} {sq'' : d ⟶ k}
    (h : sq'' = sq ≫ sq')
    {t' : ∀ W : Over U, y.torsor.sheaf.obj.obj (op W) → z.torsor.sheaf.obj.obj (op W)}
    (ht : IsSectionMapAlong sq x y t) (ht' : IsSectionMapAlong sq' y z t') :
    IsSectionMapAlong sq'' x z (fun W p => t' W (t W p)) where
  res g p := (ht'.res g _).trans (congrArg _ (ht.res g p))
  smul W a p := by
    subst h
    exact (congrArg _ (ht.smul W a p)).trans (ht'.smul W _ _)
  toB W p := by
    subst h
    exact (ht'.toB W _).trans (congrArg _ (ht.toB W p))

variable [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)]

/-- The targets of two maps along the same map of arrows are isomorphic, by an isomorphism
carrying one map to the other. -/
@[blueprint "section_map_along_iso"]
theorem exists_iso
    {t' : ∀ W : Over U, x.torsor.sheaf.obj.obj (op W) → y'.torsor.sheaf.obj.obj (op W)}
    (ht : IsSectionMapAlong sq x y t) (ht' : IsSectionMapAlong sq x y' t') :
    ∃ i : y ≅ y', ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      i.hom.toIso.hom.hom.hom.app (op W) (t W p) = t' W p := by
  let R := J.overPullback AddCommGrpCat.{w} U
  have key : ∀ (z : sliceQuotientObjects J e.left e.right e.hom U)
      (r : ∀ W : Over U, x.torsor.sheaf.obj.obj (op W) → z.torsor.sheaf.obj.obj (op W))
      (_ : IsSectionMapAlong sq x z r),
      ∃ i : (QuotientObject.pushforward (R.map sq.left) (R.map sq.right)
          (R.map_commSq (CommSq.mk sq.w.symm)).w).obj x ≅ z,
        ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
          i.hom.toIso.hom.hom.hom.app (op W)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (R.map sq.left))).hom.app
              (op W) p) = r W p := by
    intro z r hr
    obtain ⟨ρ, hρ⟩ := QuotientObject.exists_pushforward_iso_of_sections (J := J.over U)
      (R.map sq.left) (R.map sq.right) (R.map_commSq (CommSq.mk sq.w.symm)).w
      ((Functor.const (Discrete PUnit.{1})).obj x) ((Functor.const (Discrete PUnit.{1})).obj z)
      (fun _ => r) (fun _ {_ _} g p => hr.res g p) (fun _ W a p => hr.smul W a p)
      (fun _ W p => hr.toB W p) (fun _ _ _ => rfl)
    exact ⟨ρ.app ⟨⟨⟩⟩, fun W p => hρ ⟨⟨⟩⟩ W p⟩
  obtain ⟨i, hi⟩ := key y t ht
  obtain ⟨i', hi'⟩ := key y' t' ht'
  refine ⟨i.symm ≪≫ i', fun W p => ?_⟩
  have h : i.inv.toIso.hom.hom.hom.app (op W) (t W p) = _ :=
    (congrArg (i.inv.toIso.hom.hom.hom.app (op W)) (hi W p).symm).trans
      (congrArg (fun f => f.toIso.hom.hom.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (R.map sq.left))).hom.app
          (op W) p)) i.hom_inv_id)
  exact (congrArg (i'.hom.toIso.hom.hom.hom.app (op W)) h).trans (hi' W p)

end IsSectionMapAlong

variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The map of sections of an additive pushforward is along its map of arrows. -/
theorem IsAdditiveQuotientPushforward.isSectionMapAlong
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} {sq : d ⟶ e}
    {g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)}
    (hg : IsAdditiveQuotientPushforward J sq g) {U : C}
    (y : sliceQuotientObjects J d.left d.right d.hom U) :
    IsSectionMapAlong sq y
      (show sliceQuotientObjects J e.left e.right e.hom U from
        (g.toStrongTrans.app ⟨op U⟩).toFunctor.obj y) (fun W p => hg.sectionMap y W p) := by
  let R := J.overPullback AddCommGrpCat.{w} U
  let ψ := (abelianSheafToGrpSheaf (J.over U)).map (R.map sq.left)
  have key : ∀ (G : sliceQuotientObjects J d.left d.right d.hom U ⥤
      sliceQuotientObjects J e.left e.right e.hom U)
      (hG : G = sliceChainPushforward sq.left sq.right sq.w.symm U),
      IsSectionMapAlong sq y (G.obj y)
        (fun W p => pushforwardSectionOf sq.left sq.right sq.w.symm hG y W p) := by
    intro G hG
    subst hG
    have h₀ : (fun (W : Over U) (p : y.torsor.sheaf.obj.obj (op W)) =>
        pushforwardSectionOf sq.left sq.right sq.w.symm rfl y W p) =
        fun W p => (y.torsor.toMap ψ).hom.app (op W) p :=
      funext fun W => funext fun p => pushforwardSectionOf_rfl _ _ _ y W p
    rw [h₀]
    refine ⟨fun g p => ?_, fun W a p => ?_, fun W p => ?_⟩
    · exact (NatTrans.naturality_apply (y.torsor.toMap ψ).hom g.op p).symm
    · refine (Sheaf.Torsor.toMap_smul ψ y.torsor _ p).trans (congrArg (· • _) ?_)
      exact abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv
        (R.map sq.left) (op W) (Multiplicative.ofAdd a)
    · exact QuotientObject.pushforward_toB_toMap (J := J.over U) (R.map sq.left) (R.map sq.right)
        (R.map_commSq (CommSq.mk sq.w.symm)).w y W p
  exact key _ (hg.app_eq U)

end HodgeAtoms.Stack
