module

public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v₀ u₀

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
theorem totalStackPresheafMap_pair_isEquivalence
    {C : Type u₀} [Category.{v₀} C]
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    {S F G : X.CoGrothendieckᵒᵖ ⥤ Type u} (p : S ⟶ F) (q : S ⟶ G)
    (hext : ∀ y (s t : S.obj y), p.app y s = p.app y t → q.app y s = q.app y t → s = t)
    (hpair : ∀ y (a : F.obj y) (d : G.obj y), ∃ s, p.app y s = a ∧ q.app y s = d)
    (b : LocallyDiscrete Cᵒᵖ)
    (e : ((totalStackPresheafMap p).app b).toFunctor ⋙
        ((totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)).app b).toFunctor ≅
      ((totalStackPresheafMap q).app b).toFunctor ⋙
        ((totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} G)).app b).toFunctor)
    (he : ∀ x, e.hom.app x = 𝟙 x.base) :
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      ((totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)).app b).toFunctor
      ((totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} G)).app b).toFunctor
      ((totalStack (Pseudofunctor.ofPresheaf.{u + 1} S)).obj b)).obj
        ⟨((totalStackPresheafMap p).app b).toFunctor,
         ((totalStackPresheafMap q).app b).toFunctor, e⟩).IsEquivalence := by
  let I := Pseudofunctor.CoGrothendieck.ι X b.as.unop
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro x y f g h
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
    exact congrArg (fun k => k.fst.base) h
  · intro x y k
    have hk : k.fst.base = k.snd.base := by
      have h := k.w
      change k.fst.base ≫ e.hom.app y = e.hom.app x ≫ k.snd.base at h
      rw [he, he] at h
      exact (Category.comp_id k.fst.base).symm.trans (h.trans (Category.id_comp k.snd.base))
    have hs : x.fiber.down.as = S.map (I.map k.fst.base).op y.fiber.down.as := by
      apply hext (op (I.obj x.base))
      · have h : p.app (op (I.obj x.base)) x.fiber.down.as =
            F.map (I.map k.fst.base).op (p.app (op (I.obj y.base)) y.fiber.down.as) :=
          Discrete.eq_of_hom k.fst.fiber
        exact h.trans (congrArg (fun m => m y.fiber.down.as) (p.naturality (I.map k.fst.base).op)).symm
      · have h : q.app (op (I.obj x.base)) x.fiber.down.as =
            G.map (I.map k.snd.base).op (q.app (op (I.obj y.base)) y.fiber.down.as) :=
          Discrete.eq_of_hom k.snd.fiber
        rw [← hk] at h
        exact h.trans (congrArg (fun m => m y.fiber.down.as) (q.naturality (I.map k.fst.base).op)).symm
    refine ⟨⟨k.fst.base, Discrete.eqToHom hs⟩, CategoricalPullback.hom_ext ?_ ?_⟩
    · exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl Discrete.hom_eq
    · exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hk Discrete.hom_eq
  · intro z
    let R := I.op ⋙ F
    let T := I.op ⋙ G
    obtain ⟨s, hp, hq⟩ := hpair (op (I.obj z.snd.base))
      (R.map z.iso.inv.op z.fst.fiber.down.as) z.snd.fiber.down.as
    let x : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} S)).obj b :=
      ⟨z.snd.base, ULift.up (Discrete.mk s)⟩
    have hid (a : T.obj (op z.snd.base)) : a = T.map (𝟙 (op z.snd.base)) a := by
      rw [T.map_id]
      rfl
    have hinv : z.fst.fiber.down.as = R.map z.iso.hom.op (p.app (op (I.obj z.snd.base)) s) := by
      rw [hp]
      change _ = (R.map z.iso.inv.op ≫ R.map z.iso.hom.op) z.fst.fiber.down.as
      rw [← R.map_comp, ← op_comp, z.iso.hom_inv_id, op_id, R.map_id]
      rfl
    refine ⟨x, ⟨CategoricalPullback.mkIso
      { hom := ⟨z.iso.inv, Discrete.eqToHom hp⟩
        inv := ⟨z.iso.hom, Discrete.eqToHom hinv⟩
        hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ z.iso.inv_hom_id Discrete.hom_eq
        inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ z.iso.hom_inv_id Discrete.hom_eq }
      { hom := ⟨𝟙 z.snd.base, Discrete.eqToHom (hq.trans (hid _))⟩
        inv := ⟨𝟙 z.snd.base, Discrete.eqToHom (hq.symm.trans (hid _))⟩
        hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq
        inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq }
      ?_⟩⟩
    change z.iso.inv ≫ z.iso.hom = e.hom.app x ≫ 𝟙 z.snd.base
    rw [he]
    exact z.iso.inv_hom_id.trans (Category.comp_id (𝟙 z.snd.base)).symm

end HodgeAtoms.Stack
