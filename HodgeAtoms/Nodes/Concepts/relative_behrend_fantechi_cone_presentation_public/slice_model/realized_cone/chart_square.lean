module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_points
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack.api

/-!
# Functors between quotient stacks which carry points, and the trivial-torsor charts

A functor from the total category of `[B/A]` on one site to that of `[B'/A']` on another, lying over
a functor `H` of the sites, carries points if it sends points of torsors to points of torsors,
compatibly with maps, with a given effect on their values. Such a functor sends the trivial torsor of
a section of `B` to the trivial torsor of its image, naturally in the section.
-/

public section

universe w v u w' v' u'

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
  {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
  {A' B' : Sheaf J' AddCommGrpCat.{w'}} {d' : A' ⟶ B'}

/-- The functor `Φ` of total categories over `H` carries points of torsors to points of torsors,
compatibly with maps, and changes their values by the maps `c`. -/
structure PreservesQuotientPoints {H : C ⥤ C'}
    (Φ : (abelianQuotientStack J A B d).CoGrothendieck ⥤
      (abelianQuotientStack J' A' B' d').CoGrothendieck)
    (β : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅ Pseudofunctor.CoGrothendieck.forget _ ⋙ H)
    (c : ∀ x : C, B.obj.obj (op x) → B'.obj.obj (op (H.obj x))) : Prop where
  /-- Points of `y` give points of `Φ y`, compatibly with maps and values. -/
  exists_points : ∃ ψ : ∀ y, QuotientPoint y → QuotientPoint (Φ.obj y),
    (∀ {y y'} (m : y ⟶ y') (p : QuotientPoint y) (p' : QuotientPoint y'),
      QuotientPoint.MapsTo m p p' → QuotientPoint.MapsTo (Φ.map m) (ψ y p) (ψ y' p')) ∧
    ∀ y (p : QuotientPoint y) (b : B.obj.obj (op y.base)), p.HasValue b →
      (ψ y p).HasValue (B'.obj.map (β.hom.app y).op (c y.base b))

/-- Restriction along a transport followed by a restriction, applied to equal sections. -/
theorem presheaf_map_eqToHom_of_heq {P : C'ᵒᵖ ⥤ AddCommGrpCat.{w'}} {a b e : C'} (h : a = b)
    {f : e ⟶ b} {g : a ⟶ e} (hg : g ≫ f = eqToHom h) {s : P.obj (op b)} {t : P.obj (op a)}
    (hst : HEq t s) : P.map g.op (P.map f.op s) = t := by
  subst h
  obtain rfl := eq_of_heq hst
  refine (ConcreteCategory.congr_hom (P.map_comp f.op g.op) t).symm.trans ?_
  rw [← op_comp, hg, eqToHom_refl, op_id, P.map_id]
  rfl

/-- A functor `Φ` which carries points sends the trivial torsor of a section `b` of `B` to the
trivial torsor of the section `c b` of `B'`, naturally in the section, by isomorphisms with the base
components of `Φ`. -/
theorem exists_chart_square {H : C ⥤ C'}
    {Φ : (abelianQuotientStack J A B d).CoGrothendieck ⥤
      (abelianQuotientStack J' A' B' d').CoGrothendieck}
    {β : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅ Pseudofunctor.CoGrothendieck.forget _ ⋙ H}
    {c : ∀ x : C, B.obj.obj (op x) → B'.obj.obj (op (H.obj x))}
    (hΦ : PreservesQuotientPoints Φ β c)
    (χ : ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).comp
      (catObjectULift.{max u v})).comp (catULift.{max u v}) ⟶ abelianQuotientStack J A B d)
    (T : TrivialTorsorChartData J A B d χ)
    (χ' : ((CategoryTheory.Pseudofunctor.ofPresheaf.{w' + 1} (B'.obj ⋙ forget AddCommGrpCat)).comp
      (catObjectULift.{max u' v'})).comp (catULift.{max u' v'}) ⟶ abelianQuotientStack J' A' B' d')
    (T' : TrivialTorsorChartData J' A' B' d' χ')
    (s : (((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).comp
        (catObjectULift.{max u v})).comp (catULift.{max u v})).CoGrothendieck ⥤
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{w' + 1} (B'.obj ⋙ forget AddCommGrpCat)).comp
        (catObjectULift.{max u' v'})).comp (catULift.{max u' v'})).CoGrothendieck)
    (hs : s ⋙ Pseudofunctor.CoGrothendieck.forget _ = Pseudofunctor.CoGrothendieck.forget _ ⋙ H)
    (hsv : ∀ z, HEq (pt (B'.obj ⋙ forget AddCommGrpCat) (T := (s.obj z).base)
        (show ULift.{max u' v'} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w' + 1}
          (B'.obj ⋙ forget AddCommGrpCat)).obj ⟨op (s.obj z).base⟩) from (s.obj z).fiber).down)
      (c z.base (pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
          ⟨op z.base⟩) from z.fiber).down))) :
    ∃ κ : Pseudofunctor.CoGrothendieck.map χ ⋙ Φ ≅ s ⋙ Pseudofunctor.CoGrothendieck.map χ',
      ∀ z, (κ.hom.app z).base ≫ eqToHom (Functor.congr_obj hs z) =
        β.hom.app ((Pseudofunctor.CoGrothendieck.map χ).obj z) := by
  obtain ⟨ψ, hψ, hψv⟩ := hΦ.exists_points
  obtain ⟨o, ho, hon, -⟩ := exists_chart_origin χ T
  obtain ⟨o', ho', hon', hou⟩ := exists_chart_origin χ' T'
  let mχ := Pseudofunctor.CoGrothendieck.map χ
  let mχ' := Pseudofunctor.CoGrothendieck.map χ'
  let g : ∀ z, (s.obj z).base ⟶ (Φ.obj (mχ.obj z)).base := fun z =>
    eqToHom (Functor.congr_obj hs z) ≫ β.inv.app (mχ.obj z)
  have hg : ∀ z, g z ≫ β.hom.app (mχ.obj z) = eqToHom (Functor.congr_obj hs z) := fun z => by
    refine (Category.assoc _ _ _).trans ((congrArg
      (fun t => eqToHom (Functor.congr_obj hs z) ≫ t) (β.inv_hom_id_app (mχ.obj z))).trans ?_)
    exact Category.comp_id _
  have hgi : ∀ z, IsIso (g z) := fun z =>
    IsIso.comp_isIso' (inferInstanceAs (IsIso (eqToHom (Functor.congr_obj hs z))))
      (inferInstanceAs (IsIso (β.inv.app (mχ.obj z))))
  have hG : ∀ U : C', IsGroupoid ((abelianQuotientStack J' A' B' d').obj ⟨op U⟩) :=
    fun U => abelianQuotientStack_isGroupoid J' A' B' d' U
  have hex : ∀ z, ∃! m : mχ'.obj (s.obj z) ⟶ Φ.obj (mχ.obj z),
      m.base = g z ∧ QuotientPoint.MapsTo m (o' (s.obj z)) (ψ _ (o z)) := fun z =>
    hou (s.obj z) (Φ.obj (mχ.obj z)) (g z) (ψ _ (o z)) _ (hψv _ _ _ (ho z))
      (presheaf_map_eqToHom_of_heq (P := B'.obj) (Functor.congr_obj hs z) (hg z) (hsv z))
  choose m hm hmu using hex
  have hiso : ∀ z, IsIso (m z) := fun z => by
    have h1 : IsIso (m z).base := by
      rw [(hm z).1]
      exact hgi z
    have h2 : IsIso (m z).fiber := (hG (s.obj z).base).all_isIso _
    exact coGrothendieck_hom_isIso_of_components (m z)
  have hnat : ∀ {z z'} (n : z ⟶ z'), mχ'.map (s.map n) ≫ m z' = m z ≫ Φ.map (mχ.map n) := by
    intro z z' n
    have hb : (s.map n).base ≫ g z' = g z ≫ (Φ.map (mχ.map n)).base := by
      have h1 : (s.map n).base = eqToHom (Functor.congr_obj hs z) ≫ H.map n.base ≫
          eqToHom (Functor.congr_obj hs z').symm := Functor.congr_hom hs n
      have h2 : H.map n.base ≫ β.inv.app (mχ.obj z') =
          β.inv.app (mχ.obj z) ≫ (Φ.map (mχ.map n)).base := β.inv.naturality (mχ.map n)
      rw [h1]
      refine Eq.trans ?_ ((congrArg (fun t => eqToHom (Functor.congr_obj hs z) ≫ t) h2).trans
        (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).trans
        (congrArg (fun t => eqToHom (Functor.congr_obj hs z) ≫ t) ?_)
      refine (Category.assoc _ _ _).trans (congrArg (fun t => H.map n.base ≫ t) ?_)
      exact eqToHom_trans_assoc _ _ _ |>.trans (Category.id_comp _)
    have hu := hou (s.obj z) (Φ.obj (mχ.obj z')) ((s.map n).base ≫ g z') (ψ _ (o z')) _
      (hψv _ _ _ (ho z')) (by
        have h := ((hon' (s.map n)).comp (hm z').2).restrict_value (hψv _ _ _ (ho z'))
        refine Eq.trans ?_ (h.eq.symm.trans (ho' (s.obj z)).eq)
        exact congrArg (fun t : (s.obj z).base ⟶ (Φ.obj (mχ.obj z')).base => B'.obj.map t.op _)
          (congrArg ((s.map n).base ≫ ·) (hm z').1.symm))
    refine hu.unique ⟨congrArg ((s.map n).base ≫ ·) (hm z').1, (hon' (s.map n)).comp (hm z').2⟩
      ⟨?_, (hm z).2.comp (hψ _ _ _ (hon n))⟩
    exact (congrArg (· ≫ (Φ.map (mχ.map n)).base) (hm z).1).trans hb.symm
  let κ : s ⋙ mχ' ≅ mχ ⋙ Φ := NatIso.ofComponents (fun z => haveI := hiso z; asIso (m z)) hnat
  refine ⟨κ.symm, fun z => ?_⟩
  have h1 : (κ.inv.app z).base ≫ g z = 𝟙 _ := by
    have h := congrArg (fun t => (Pseudofunctor.CoGrothendieck.forget _).map t)
      (κ.inv_hom_id_app z)
    refine Eq.trans ?_ h
    exact congrArg ((κ.inv.app z).base ≫ ·) (hm z).1.symm
  refine (congrArg ((κ.inv.app z).base ≫ ·) (hg z)).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β.hom.app (mχ.obj z)) h1).trans ?_)
  exact Category.id_comp _

end HodgeAtoms.Stack
