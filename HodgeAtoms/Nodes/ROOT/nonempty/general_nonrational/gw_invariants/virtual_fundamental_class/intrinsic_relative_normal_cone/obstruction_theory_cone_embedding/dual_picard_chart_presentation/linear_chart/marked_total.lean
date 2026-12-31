module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck

set_option backward.isDefEq.respectTransparency false

/-- Two total equivalences over schemes matching the identity points
of two charts give a fibrewise equivalence identifying the chart maps. -/
theorem chartStrongEquivalence_of_total_point
    {P Q : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1}}
    (hQ : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid (Q.obj ⟨U⟩))
    {C : Scheme.{0}} (a : (schemeStack C).toSchPseudofunctor ⟶ P)
    (b : (schemeStack C).toSchPseudofunctor ⟶ Q)
    {D : Type*} [Category* D] (p : D ⥤ Scheme.{0}) (z : D) (r : p.obj z ≅ C)
    (f : P.CoGrothendieck ≌ D) (g : D ≌ Q.CoGrothendieck)
    (u : f.functor ⋙ p ≅ Pseudofunctor.CoGrothendieck.forget P)
    (v : g.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q ≅ p)
    (i : f.functor.obj ⟨C, (a.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩⟩ ≅ z)
    (hi : p.map i.hom ≫ r.hom = u.hom.app ⟨C, (a.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩⟩)
    (j : g.functor.obj z ≅ ⟨C, (b.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩⟩)
    (hj : j.hom.base = v.hom.app z ≫ r.hom) :
    ∃ Φ : P ⟶ Q, (∀ T : Scheme.{0}, (Φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (a ≫ Φ ≅ b) := by
  let x : P.CoGrothendieck := ⟨C, (a.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩⟩
  let y := (b.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩
  let π := Pseudofunctor.CoGrothendieck.forget Q
  let ov := Functor.associator f.functor g.functor π ≪≫ Functor.isoWhiskerLeft f.functor v ≪≫ u
  obtain ⟨Φ, e, he⟩ := strongTrans_of_fibredFunctor hQ (f.functor ⋙ g.functor) ov
  have hΦ : (Pseudofunctor.CoGrothendieck.map Φ).IsEquivalence :=
    Functor.isEquivalence_of_iso e.symm
  refine ⟨Φ, strongTrans_app_isEquiv_of_coGrothendieck_map_isEquiv hQ Φ hΦ, ?_⟩
  let k : (Pseudofunctor.CoGrothendieck.map Φ).obj x ⟶ ⟨C, y⟩ :=
    e.hom.app x ≫ g.functor.map i.hom ≫ j.hom
  have hk : k.base = 𝟙 C := by
    have hj' : π.map j.hom = v.hom.app z ≫ r.hom := hj
    change π.map (e.hom.app x ≫ g.functor.map i.hom ≫ j.hom) = _
    rw [Functor.map_comp, Functor.map_comp, hj', ← Category.assoc (π.map (g.functor.map i.hom)),
      ← Functor.comp_map, v.hom.naturality, Category.assoc, hi]
    have hov : ov.hom.app x = v.hom.app (f.functor.obj x) ≫ u.hom.app x :=
      Category.id_comp _
    have h := he x
    rw [hov] at h
    exact h
  let m : ((a ≫ Φ).app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩ ⟶ y :=
    k.fiber ≫ eqToHom (congrArg (fun l : C ⟶ C => (Q.map l.op.toLoc).toFunctor.obj y) hk) ≫
      (Q.mapId ⟨op C⟩).hom.toNatTrans.app y
  have : IsIso m := (hQ (op C)).all_isIso m
  exact ⟨(Pseudofunctor.yonedaEquiv Q C).functor.preimageIso
    (X := a ≫ Φ) (Y := b) (asIso m)⟩

end HodgeAtoms.Stack
