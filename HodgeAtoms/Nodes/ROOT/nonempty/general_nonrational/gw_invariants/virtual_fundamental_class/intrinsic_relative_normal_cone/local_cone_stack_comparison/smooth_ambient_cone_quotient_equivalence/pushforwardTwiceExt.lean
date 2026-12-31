module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence

public section

universe w v u
open CategoryTheory Opposite
namespace HodgeAtoms.Stack

theorem QuotientObject.pushforward_twice_hom_ext
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
    (a : A ⟶ A') (b : B ⟶ B') (h : d ≫ b = a ≫ d')
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') (h' : d' ≫ b' = a' ≫ d'')
    (x : QuotientObject J A B d) {y : QuotientObject J A'' B'' d''}
    {f g : (QuotientObject.pushforward a' b' h').obj
      ((QuotientObject.pushforward a b h).obj x) ⟶ y}
    (he : ∀ (W : C) (p : x.torsor.sheaf.obj.obj (op W)),
      let G := abelianSheafToGrpSheaf J
      let q := ((x.torsor.map (G.map a)).toMap (G.map a')).hom.app (op W)
        ((x.torsor.toMap (G.map a)).hom.app (op W) p)
      f.toIso.hom.hom.hom.app (op W) q = g.toIso.hom.hom.hom.app (op W) q) :
    f = g := by
  let coh := QuotientObject.pushforward_coherence (J := J)
  let c := coh.choose_spec.choose a b h a' b' h'
  apply (cancel_epi (c.hom.app x)).mp
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  have hc := coh.choose_spec.choose_spec.2.2.2.2.2 a b h a' b' h' x W p 0 0
  simp only [map_zero, add_zero, ofAdd_zero, map_one, one_smul] at hc
  let G := abelianSheafToGrpSheaf J
  let q := ((x.torsor.map (G.map a)).toMap (G.map a')).hom.app (op W)
    ((x.torsor.toMap (G.map a)).hom.app (op W) p)
  have hq : (c.hom.app x).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap (G.map (a ≫ a'))).hom.app (op W) p) = q :=
    (congrArg ((c.hom.app x).toIso.hom.hom.hom.app (op W)) hc.symm).trans
      (congrArg (fun k => k.toIso.hom.hom.hom.app (op W) q)
        (congrFun (congrArg NatTrans.app c.inv_hom_id) x))
  exact (congrArg (f.toIso.hom.hom.hom.app (op W)) hq).trans
    ((he W p).trans (congrArg (g.toIso.hom.hom.hom.app (op W)) hq.symm))

end HodgeAtoms.Stack
