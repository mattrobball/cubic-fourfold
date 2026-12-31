module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPullback

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι forget)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardFibreTransport {N X Z : StackInGroupoids.{0}} {U : Scheme.{0}}
    (p : StackInGroupoids.Hom N X) (u : StackInGroupoids.Hom (schemeStack U) X)
    {M D : Type*} [Category* M] [Category* D] {r : M ⥤ D} {q : D}
    (G : Z.toSchPseudofunctor.CoGrothendieck ⥤ CostructuredArrow r q) [G.IsEquivalence]
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ M) [n.IsEquivalence]
    (b : X.toSchPseudofunctor.CoGrothendieck ⥤ D) [b.IsEquivalence]
    (s : n ⋙ r ≅ map p ⋙ b) (B : D ⥤ Scheme.{0})
    (a : n ⋙ r ⋙ B ≅ forget N.toSchPseudofunctor)
    (z : G ⋙ CostructuredArrow.proj r q ⋙ r ⋙ B ≅ forget Z.toSchPseudofunctor) :
    let t : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} p u)
    let R := map (TauCeti.Stack.twoFiberProduct.snd.{1,0} p u)
    ∀ i : b.obj ((map u).obj t) ≅ q,
    ∃ φ : StackInGroupoids.Hom Z (twoFibreProductStack p u), φ.IsFiberwiseEquiv ∧
      ∃ α : map φ ⋙ L ⋙ n ≅ G ⋙ CostructuredArrow.proj r q,
        ∀ x, let y := (map φ).obj x
             (∀ f : R.obj y ⟶ t, r.map (α.hom.app x) ≫ (G.obj x).hom =
               s.hom.app (L.obj y) ≫ b.map
                 ((ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫ (map u).map f) ≫ i.hom) ∧
             B.map (r.map (α.inv.app x)) ≫ a.hom.app (L.obj y) = z.hom.app x := by
  intro t L R i
  obtain ⟨E, he, hl, ho⟩ := chartPullbackTotalEquivalence p u
  let J := CostructuredArrow.proj (map p) ((map u).obj t)
  let ha : E ⋙ J ⋙ n ⋙ r ⋙ B ≅ forget (twoFibreProductStack p u).toSchPseudofunctor :=
    Functor.isoWhiskerLeft (E ⋙ J) a ≪≫ eqToIso
      (show (E ⋙ J) ⋙ forget N.toSchPseudofunctor =
        forget (twoFibreProductStack p u).toSchPseudofunctor by rw [show E ⋙ J = L from hl]; rfl)
  obtain ⟨φ, hf, α, hα⟩ := chartForwardTotalTransport
    (A := twoFibreProductStack p u) (Z := Z) E G n b s i B ha z
  let d := eqToIso (show L = E ⋙ J from hl.symm)
  let c := Functor.isoWhiskerLeft (map φ) (Functor.isoWhiskerRight d n)
  refine ⟨φ, hf, c ≪≫ α, fun x => ?_⟩
  let y := (map φ).obj x
  have h := (hα x).1
  have k := (hα x).2
  constructor
  · intro f
    let m : (map p).obj (L.obj y) ⟶ (map u).obj t :=
      (ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫ (map u).map f
    have hd : (map p).map (d.hom.app y) ≫ (E.obj y).hom = m := by
      have e := CostructuredArrow.w (eqToHom (ho y f).symm)
      have e' : (eqToHom (ho y f).symm).left = d.hom.app y := by
        change J.map (eqToHom (ho y f).symm) = _
        simp only [eqToHom_map, d, eqToIso.hom, eqToHom_app]
      rw [e'] at e
      exact e
    change r.map (n.map (d.hom.app y) ≫ α.hom.app x) ≫ (G.obj x).hom =
      s.hom.app (L.obj y) ≫ b.map m ≫ i.hom
    have sn : r.map (n.map (d.hom.app y)) ≫ s.hom.app (E.obj y).left =
        s.hom.app (L.obj y) ≫ b.map ((map p).map (d.hom.app y)) := s.hom.naturality _
    rw [Functor.map_comp, Category.assoc, h, ← Category.assoc, sn, Category.assoc,
      ← hd, Functor.map_comp b, Category.assoc]
  · change B.map (r.map (α.inv.app x ≫ n.map (d.inv.app y))) ≫ a.hom.app (L.obj y) = _
    have an : B.map (r.map (n.map (d.inv.app y))) ≫ a.hom.app (L.obj y) =
        a.hom.app (E.obj y).left ≫ (forget N.toSchPseudofunctor).map (d.inv.app y) :=
      a.hom.naturality _
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, an]
    have e : ha.hom.app y =
        a.hom.app (E.obj y).left ≫ (forget N.toSchPseudofunctor).map (d.inv.app y) := by
      simp only [ha, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app, d, eqToIso.inv, eqToIso.hom, eqToHom_app, eqToHom_map]
      rfl
    rw [← e]
    exact k

end HodgeAtoms.Stack.CotangentLocal
