module

public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v₀ u₀

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
theorem totalStackPresheafMap_section_square
    {C : Type u₀} [Category.{v₀} C]
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    {S F G : X.CoGrothendieckᵒᵖ ⥤ Type u} (p : S ⟶ F) (q : S ⟶ G) (i : F ⟶ S)
    (s : ∀ y : X.CoGrothendieck, G.obj (op ((Pseudofunctor.CoGrothendieck.map (𝟙 X)).obj y)))
    (hs : ∀ {y' y : X.CoGrothendieck} (f : y' ⟶ y),
      s y' = G.map ((Pseudofunctor.CoGrothendieck.map (𝟙 X)).map f).op (s y))
    (hext : ∀ y (a d : S.obj y), p.app y a = p.app y d → q.app y a = q.app y d → a = d)
    (hp : ∀ y a, p.app y (i.app y a) = a)
    (hq : ∀ y a, q.app y (i.app y a) = s y.unop)
    (hx : IsGroupoidValued X)
    (hg : IsGroupoidValued (totalStack (Pseudofunctor.ofPresheaf.{u + 1} G)))
    (ht : IsGroupoidValued (totalStack (Pseudofunctor.ofPresheaf.{u + 1} S))) :
    ∃ sq : TwoCartesianSquare (totalStackPresheafLift (𝟙 X) G s hs) (totalStackPresheafMap q),
      sq.apex = totalStack (Pseudofunctor.ofPresheaf.{u + 1} F) ∧
      HEq sq.fst (totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)) ∧
      HEq sq.snd (totalStackPresheafMap i) := by
  let π := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)
  let Z := totalStackPresheafLift (𝟙 X) G s hs
  have hcomm : ∃ e : π ≫ Z ≅ totalStackPresheafMap i ≫ totalStackPresheafMap q,
      ∀ b x, ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)).hom.app x).base =
        𝟙 x.base := by
    refine ⟨Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk
      (NatIso.ofComponents (fun x => ?_) ?_)) ?_, ?_⟩
    · let R := (Pseudofunctor.CoGrothendieck.ι X b.as.unop).op ⋙ G
      have hid (a : R.obj (op x.base)) : a = R.map (𝟙 (op x.base)) a := by
        rw [R.map_id]
        rfl
      have h := hq (op ⟨b.as.unop, x.base⟩) x.fiber.down.as
      exact
        { hom := ⟨𝟙 x.base, Discrete.eqToHom (h.symm.trans (hid _))⟩
          inv := ⟨𝟙 x.base, Discrete.eqToHom (h.trans (hid _))⟩
          hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq
          inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq }
    · intro x y f
      exact Pseudofunctor.CoGrothendieck.Hom.ext _ _
        ((Category.comp_id f.base).trans (Category.id_comp f.base).symm) Discrete.hom_eq
    · intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
      simp only [Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) =
        (𝟙 _ ≫ ((𝟙 X : X ⟶ X).naturality f).hom.toNatTrans.app x.base) ≫ (X.map f).toFunctor.map (𝟙 x.base)
      simp only [Pseudofunctor.StrongTrans.id_naturality_hom_app, Category.comp_id]
      exact ((Category.id_comp _).trans ((X.map f).toFunctor.map_id x.base)).symm
    · intro b x
      simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
        @Pseudofunctor.StrongTrans.isoMk_hom_as_app, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app]
  obtain ⟨e, he⟩ := hcomm
  refine ⟨⟨hx, hg, ht, _, π, totalStackPresheafMap i, e, ?_⟩, rfl, HEq.rfl, HEq.rfl⟩
  intro b
  let I := Pseudofunctor.CoGrothendieck.ι X b.unop
  let E := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩)
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro x y f g h
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ (congrArg (fun k => k.fst) h) Discrete.hom_eq
  · intro x y k
    have hk : k.fst = k.snd.base := by
      have h := congrArg (fun m => m.base) k.w
      change k.fst ≫ (E.hom.app y).base = (E.hom.app x).base ≫ k.snd.base at h
      rw [show (E.hom.app y).base = 𝟙 y.base from he _ y,
        show (E.hom.app x).base = 𝟙 x.base from he _ x] at h
      exact (Category.comp_id k.fst).symm.trans (h.trans (Category.id_comp k.snd.base))
    have h : i.app (op (I.obj x.base)) x.fiber.down.as =
        S.map (I.map k.snd.base).op (i.app (op (I.obj y.base)) y.fiber.down.as) :=
      Discrete.eq_of_hom k.snd.fiber
    have h' := h.trans (congrArg (fun m => m y.fiber.down.as)
      (i.naturality (I.map k.snd.base).op)).symm
    have hs' := congrArg (fun t => p.app (op (I.obj x.base)) t) h'
    change p.app _ (i.app _ _) = p.app _ (i.app _ _) at hs'
    rw [hp, hp] at hs'
    refine ⟨⟨k.snd.base, Discrete.eqToHom hs'⟩, CategoricalPullback.hom_ext hk.symm ?_⟩
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl Discrete.hom_eq
  · intro z
    let y := op (I.obj z.snd.base)
    let a := p.app y z.snd.fiber.down.as
    let x : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)).obj ⟨b⟩ :=
      ⟨z.snd.base, ULift.up (Discrete.mk a)⟩
    have h : i.app y a = z.snd.fiber.down.as := by
      refine hext y _ _ (hp y a) ?_
      have hz : q.app y z.snd.fiber.down.as =
          G.map (I.map z.iso.inv.base).op (s (I.obj z.fst)) := Discrete.eq_of_hom z.iso.inv.fiber
      exact (hq y a).trans ((totalStackPresheafLiftFiber_map_eq (𝟙 X) G s hs ⟨b⟩
        z.iso.inv.base).trans hz.symm)
    let T := I.op ⋙ S
    have hid (t : T.obj (op z.snd.base)) : t = T.map (𝟙 (op z.snd.base)) t := by
      rw [T.map_id]
      rfl
    have hinv : z.iso.inv.base ≫ z.iso.hom.base = 𝟙 z.snd.base :=
      congrArg (fun m => m.base) z.iso.inv_hom_id
    refine ⟨x, ⟨CategoricalPullback.mkIso
      { hom := z.iso.inv.base
        inv := z.iso.hom.base
        hom_inv_id := hinv
        inv_hom_id := congrArg (fun m => m.base) z.iso.hom_inv_id }
      { hom := ⟨𝟙 z.snd.base, Discrete.eqToHom (h.trans (hid _))⟩
        inv := ⟨𝟙 z.snd.base, Discrete.eqToHom (h.symm.trans (hid _))⟩
        hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq
        inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq }
      ?_⟩⟩
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
    change z.iso.inv.base ≫ z.iso.hom.base = (E.hom.app x).base ≫ 𝟙 z.snd.base
    exact hinv.trans ((he ⟨b⟩ x).symm.trans (Category.comp_id _).symm)

end HodgeAtoms.Stack
