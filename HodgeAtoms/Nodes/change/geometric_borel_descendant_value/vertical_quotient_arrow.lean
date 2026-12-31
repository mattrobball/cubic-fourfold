module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fill

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- For a prescribed map of pointed torsors the evaluated arrow specifies
a quotient arrow, and a diagram arrow realizes one exactly when it realizes
the other over this torsor map. -/
theorem pointedTorsorSectionArrow {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category D] (W : D ⥤ StackActionQuotientTotal G A)
    (s : PointedTorsorFamily (G := G) (W ⋙ Pseudofunctor.CoGrothendieck.forget _)) :
    let X (a : D) : F.CoGrothendieck :=
      ⟨(W.obj a).base.base, coherentEquivariantMap_at G A
        ((torsorTotalSpace G).obj (W.obj a).base) _ (s.sec a) (W.obj a).fiber⟩
    ∃ (L : D ⥤ F.CoGrothendieck) (h : ∀ a, L.obj a = X a),
      (∀ {a b} (f : a ⟶ b),
        (eqToHom (h a).symm ≫ L.map f ≫ eqToHom (h b)).base = (W.map f).base.base) ∧
      ∀ {a b : D} (t : (W.obj a).base ⟶ (W.obj b).base),
        s.sec a ≫ ((torsorTotalSpace G).map t).hom = t.base ≫ s.sec b →
        ∀ (g : X a ⟶ X b), g.base = t.base →
        ∃ n : W.obj a ⟶ W.obj b, n.base = t ∧
          ∀ f : a ⟶ b, W.map f = n ↔
            (W.map f).base = t ∧ eqToHom (h a).symm ≫ L.map f ≫ eqToHom (h b) = g := by
  intro X
  let V := s.evaluation A hF
  let J := actionSectionFunctor A hF
  obtain ⟨L,h,j,hj,hl⟩ := pointedTorsorSectionTotal G A hF W s
  refine ⟨L,h,fun f => (hl f).1,?_⟩
  intro a b t ht g hg
  obtain ⟨θ,hθ,ξ,hξ,hu⟩ := pointedTorsorSectionFill G A hF W s j hj t ht g hg
  refine ⟨⟨t, ξ⟩, rfl, ?_⟩
  intro f
  suffices (W.map f).base = t →
      (W.map f = ⟨t, ξ⟩ ↔ eqToHom (h a).symm ≫ L.map f ≫ eqToHom (h b) = g) by
    exact ⟨fun e => ⟨congrArg Pseudofunctor.CoGrothendieck.Hom.base e,
      (this (congrArg Pseudofunctor.CoGrothendieck.Hom.base e)).mp e⟩,
      fun e => (this e.1).mpr e.2⟩
  intro hf
  subst t
  have hθ' := eq_of_heq (hθ f rfl)
  let r := eqToHom (h a).symm ≫ L.map f ≫ eqToHom (h b)
  have hr : r.base = g.base := (hl f).1.trans hg.symm
  have hh : ((j b).hom ≫ J.map r.op ≫ (j a).inv) ≫ (V.ev a).map (W.map f).fiber = θ := by
    rw [Category.assoc, Category.assoc]
    exact (hl f).2.trans hθ'
  constructor
  · intro e
    have hξ' : (W.map f).fiber = ξ := by
      have e' : (⟨(W.map f).base, (W.map f).fiber⟩ : W.obj a ⟶ W.obj b) =
          ⟨(W.map f).base, ξ⟩ := e
      injection e'
    have hK : ∀ c, IsGroupoid ((PointedTorsorFamily.Kd A).obj c) :=
      fun _ => coherentEquivariantMapFibreGroupoid G A hF _
    have he : J.map r.op = J.map g.op := by
      rw [hξ'] at hh
      apply (cancel_mono (j a).inv).mp
      apply (cancel_epi (j b).hom).mp
      exact (cancel_mono ((V.ev a).map ξ)).mp (hh.trans hξ.symm)
    have hb := Functor.congr_hom (actionSectionFunctor_forget A hF) g.op
    have uniq := actionSectionFunctor_existsUnique_map A hF g.base (J.map g.op) (by
      change (Pseudofunctor.Grothendieck.forget A.action).map (J.map g.op) ≫ _ = _
      rw [show (Pseudofunctor.Grothendieck.forget A.action).map (J.map g.op) = _ from hb]
      simp
      rfl)
    exact uniq.unique ⟨hr, he⟩ ⟨rfl, rfl⟩
  · intro e
    change r = g at e
    rw [e] at hh
    exact congrArg (fun l => (⟨(W.map f).base, l⟩ : W.obj a ⟶ W.obj b)) (hu _ hh)

end HodgeAtoms.Stack
