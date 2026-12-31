module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe w v u w₂

private lemma map_mapId_inv_comp_mapComp {C : Type u} [Category.{v} C]
    (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w₂}) {a b : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (X : G.obj a) :
    (G.map f).toFunctor.map ((G.mapId a).inv.toNatTrans.app X) ≫
        (G.mapComp (𝟙 a) f).inv.toNatTrans.app X =
      eqToHom (by rw [Category.id_comp]; rfl) := by
  rw [Pseudofunctor.mapComp_id_left_inv_app, ← Functor.map_comp_assoc,
    Cat.Hom.inv_hom_id_toNatTrans_app, Functor.map_id]
  refine (Category.id_comp _).trans ?_
  have h : (λ_ f).inv = eqToHom (Category.id_comp f).symm := Subsingleton.elim _ _
  rw [h, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]

private lemma mapId_inv_comp_mapComp {C : Type u} [Category.{v} C]
    (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w₂}) {a b : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (X : G.obj a) :
    (G.mapId b).inv.toNatTrans.app ((G.map f).toFunctor.obj X) ≫
        (G.mapComp f (𝟙 b)).inv.toNatTrans.app X =
      eqToHom (by rw [Category.comp_id]; rfl) := by
  rw [Pseudofunctor.mapComp_id_right_inv_app, ← Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
  refine (Category.id_comp _).trans ?_
  have h : (ρ_ f).inv = eqToHom (Category.comp_id f).symm := Subsingleton.elim _ _
  rw [h, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]

/-- The fibre composite of two total morphisms over identities, inverse to each other. -/
private lemma fiber_inverse_pair {C : Type u} [Category.{v} C]
    (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w₂}) {a : LocallyDiscrete Cᵒᵖ}
    {X Y : G.obj a} (g : X ⟶ Y) (g' : Y ⟶ X) (h : g ≫ g' = 𝟙 X) :
    (g ≫ (G.mapId a).inv.toNatTrans.app Y) ≫
        (G.map (𝟙 a)).toFunctor.map (g' ≫ (G.mapId a).inv.toNatTrans.app X) ≫
          (G.mapComp (𝟙 a) (𝟙 a)).inv.toNatTrans.app X =
      (G.mapId a).inv.toNatTrans.app X ≫ eqToHom (by rw [Category.id_comp]) := by
  simp only [Functor.map_comp, Category.assoc]
  rw [map_mapId_inv_comp_mapComp, ← Category.assoc ((G.mapId a).inv.toNatTrans.app Y)]
  have hn : g' ≫ (G.mapId a).inv.toNatTrans.app X =
      (G.mapId a).inv.toNatTrans.app Y ≫ (G.map (𝟙 a)).toFunctor.map g' :=
    (G.mapId a).inv.toNatTrans.naturality g'
  rw [← hn, Category.assoc, ← Category.assoc g, h]
  exact Category.id_comp _

/-- Naturality of the total morphisms built from fibre maps over identities. -/
private lemma fiber_naturality_square {C : Type u} [Category.{v} C]
    (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w₂}) {a b : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) {P P' : G.obj b} {Q Q' : G.obj a}
    (p : P ⟶ (G.map f).toFunctor.obj Q) (t : Q ⟶ Q') (s : P ⟶ P')
    (p' : P' ⟶ (G.map f).toFunctor.obj Q') (sq : p ≫ (G.map f).toFunctor.map t = s ≫ p') :
    p ≫ (G.map f).toFunctor.map (t ≫ (G.mapId a).inv.toNatTrans.app Q') ≫
        (G.mapComp (𝟙 a) f).inv.toNatTrans.app Q' =
      ((s ≫ (G.mapId b).inv.toNatTrans.app P') ≫ (G.map (𝟙 b)).toFunctor.map p' ≫
          (G.mapComp f (𝟙 b)).inv.toNatTrans.app Q') ≫
        eqToHom (by rw [Category.id_comp, Category.comp_id]) := by
  have hn : p' ≫ (G.mapId b).inv.toNatTrans.app ((G.map f).toFunctor.obj Q') =
      (G.mapId b).inv.toNatTrans.app P' ≫ (G.map (𝟙 b)).toFunctor.map p' :=
    (G.mapId b).inv.toNatTrans.naturality p'
  rw [Functor.map_comp, Category.assoc, map_mapId_inv_comp_mapComp, ← Category.assoc, sq]
  simp only [Category.assoc]
  rw [← Category.assoc ((G.mapId b).inv.toNatTrans.app P'), ← hn, Category.assoc,
    ← Category.assoc ((G.mapId b).inv.toNatTrans.app _), mapId_inv_comp_mapComp, eqToHom_trans]

/-- An isomorphism of strong transformations induces an isomorphism of the functors they induce
on contravariant Grothendieck total categories. -/
def coGrothendieckMapIsoOfIso {C : Type u} [Category.{v} C]
    {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w₂}} {α β : F ⟶ G} (θ : α ≅ β) :
    Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map β :=
  NatIso.ofComponents
    (fun x =>
      { hom := { base := 𝟙 x.base,
                 fiber := (θ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
                   (G.mapId ⟨op x.base⟩).inv.toNatTrans.app
                     ((β.app ⟨op x.base⟩).toFunctor.obj x.fiber) },
        inv := { base := 𝟙 x.base,
                 fiber := (θ.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
                   (G.mapId ⟨op x.base⟩).inv.toNatTrans.app
                     ((α.app ⟨op x.base⟩).toFunctor.obj x.fiber) },
        hom_inv_id := by
          apply Pseudofunctor.CoGrothendieck.Hom.ext
          · have hθ : (θ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
                (θ.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber = 𝟙 _ := by
              exact congrArg
                (fun m => (m.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) θ.hom_inv_id
            exact fiber_inverse_pair G _ _ hθ
          · exact Category.comp_id _,
        inv_hom_id := by
          apply Pseudofunctor.CoGrothendieck.Hom.ext
          · have hθ : (θ.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
                (θ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber = 𝟙 _ := by
              exact congrArg
                (fun m => (m.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) θ.inv_hom_id
            exact fiber_inverse_pair G _ _ hθ
          · exact Category.comp_id _ })
    (by
      intro x y f
      apply Pseudofunctor.CoGrothendieck.Hom.ext
      · have h1 := congrArg (fun m => m.toNatTrans.app y.fiber)
          (θ.hom.as.naturality f.base.op.toLoc)
        have h2 := (θ.hom.as.app ⟨op x.base⟩).toNatTrans.naturality f.fiber
        refine fiber_naturality_square G f.base.op.toLoc _ _ _ _ ?_
        dsimp at h1
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1.symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans
            (Category.assoc _ _ _))))
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The components of `coGrothendieckMapIsoOfIso`. -/
theorem coGrothendieckMapIsoOfIso_hom_app {C : Type u} [Category.{v} C]
    {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w₂}} {α β : F ⟶ G} (θ : α ≅ β)
    (x : F.CoGrothendieck) :
    (coGrothendieckMapIsoOfIso θ).hom.app x =
      ({ base := 𝟙 x.base,
         fiber := (θ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
           (G.mapId ⟨op x.base⟩).inv.toNatTrans.app
             ((β.app ⟨op x.base⟩).toFunctor.obj x.fiber) } :
        (Pseudofunctor.CoGrothendieck.map α).obj x ⟶
          (Pseudofunctor.CoGrothendieck.map β).obj x) := by
  unfold coGrothendieckMapIsoOfIso
  rfl

end HodgeAtoms
