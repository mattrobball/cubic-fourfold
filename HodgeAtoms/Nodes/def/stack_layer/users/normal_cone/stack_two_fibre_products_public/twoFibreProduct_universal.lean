module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

/-!
# Projections and universal property of the 2-fibre product of pseudofunctors

For pseudofunctors `F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` on any category `C` and strong
transformations `f : F ⟶ G`, `g : H ⟶ G`, the projections `F ×_G H ⟶ F` and `F ×_G H ⟶ H` of
the 2-fibre product `TauCeti.Stack.twoFiberProduct f g` (fibres: Mathlib's categorical pullbacks), the
invertible modification `π_F ≫ f ≅ π_H ≫ g`, the 2-universal property, and rebracketing and
exchange of iterated 2-fibre products.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite

universe v w v₁ u₁

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans
open CategoricalPullback

section

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  (f : F ⟶ G) (g : H ⟶ G)


/-- The 2-universal property of `F ×_G H`: for groupoid-valued `K`, composing with the
projections is an equivalence from the category of strong transformations `K ⟶ F ×_G H` and
modifications to the category of triples `(A, B, θ)` (`A : K ⟶ F`, `B : K ⟶ H`,
`θ : A ≫ f ≅ B ≫ g` invertible); stated as essential surjectivity and full faithfulness. -/
@[blueprint "def.stack_layer.users.normal_cone.stack_two_fibre_products.two_universal_property"]
theorem twoFibreProduct_universal (K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}) :
    (∀ (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g),
      ∃ (L : K ⟶ TauCeti.Stack.twoFiberProduct f g) (eA : L ≫ TauCeti.Stack.twoFiberProduct.fst f g ≅ A)
        (eB : L ≫ TauCeti.Stack.twoFiberProduct.snd f g ≅ B),
        eA.hom ▷ f ≫ θ.hom = (α_ L (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫
          L ◁ (twoFibreProductComm f g).hom ≫ (α_ L (TauCeti.Stack.twoFiberProduct.snd f g) g).inv ≫
            eB.hom ▷ g) ∧
    (∀ (L L' : K ⟶ TauCeti.Stack.twoFiberProduct f g)
      (μA : L ≫ TauCeti.Stack.twoFiberProduct.fst f g ⟶ L' ≫ TauCeti.Stack.twoFiberProduct.fst f g)
      (μB : L ≫ TauCeti.Stack.twoFiberProduct.snd f g ⟶ L' ≫ TauCeti.Stack.twoFiberProduct.snd f g),
      μA ▷ f ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫
          L' ◁ (twoFibreProductComm f g).hom ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.snd f g) g).inv =
        (α_ L (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫ L ◁ (twoFibreProductComm f g).hom ≫
          (α_ L (TauCeti.Stack.twoFiberProduct.snd f g) g).inv ≫ μB ▷ g →
      ∃! ν : L ⟶ L', ν ▷ TauCeti.Stack.twoFiberProduct.fst f g = μA ∧ ν ▷ TauCeti.Stack.twoFiberProduct.snd f g = μB) := by
  constructor
  · intro A B θ
    have hθ_hom_inv : ∀ (b : LocallyDiscrete Cᵒᵖ) (k : K.obj b),
        (θ.hom.as.app b).toNatTrans.app k ≫ (θ.inv.as.app b).toNatTrans.app k = 𝟙 _ := fun b k =>
      congrArg (fun (t : (A ≫ f) ⟶ (A ≫ f)) => (t.as.app b).toNatTrans.app k) θ.hom_inv_id
    have hθ_inv_hom : ∀ (b : LocallyDiscrete Cᵒᵖ) (k : K.obj b),
        (θ.inv.as.app b).toNatTrans.app k ≫ (θ.hom.as.app b).toNatTrans.app k = 𝟙 _ := fun b k =>
      congrArg (fun (t : (B ≫ g) ⟶ (B ≫ g)) => (t.as.app b).toNatTrans.app k) θ.inv_hom_id
    let Lapp (b : LocallyDiscrete Cᵒᵖ) :
        K.obj b ⥤ CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor :=
      { obj k :=
          { fst := (A.app b).toFunctor.obj k
            snd := (B.app b).toFunctor.obj k
            iso :=
              { hom := (θ.hom.as.app b).toNatTrans.app k
                inv := (θ.inv.as.app b).toNatTrans.app k
                hom_inv_id := hθ_hom_inv b k
                inv_hom_id := hθ_inv_hom b k } }
        map {k₁ k₂} φ :=
          { fst := (A.app b).toFunctor.map φ
            snd := (B.app b).toFunctor.map φ
            w := (θ.hom.as.app b).toNatTrans.naturality φ }
        map_id k := by
          apply CategoricalPullback.hom_ext <;> simp
        map_comp φ ψ := by
          apply CategoricalPullback.hom_ext <;> simp }
    let Lnat {a b : LocallyDiscrete Cᵒᵖ} (u : a ⟶ b) :
        (K.map u).toFunctor ⋙ Lapp b ≅ Lapp a ⋙ ((TauCeti.Stack.twoFiberProduct f g).map u).toFunctor :=
      NatIso.ofComponents
        (fun k => CategoricalPullback.mkIso
          ((Cat.Hom.toNatIso (A.naturality u)).app k)
          ((Cat.Hom.toNatIso (B.naturality u)).app k)
          (by
            have hmap : (((TauCeti.Stack.twoFiberProduct f g).map u).toFunctor.obj ((Lapp a).obj k)).iso.hom =
                (f.naturality u).hom.toNatTrans.app ((A.app a).toFunctor.obj k) ≫
                  (G.map u).toFunctor.map ((θ.hom.as.app a).toNatTrans.app k) ≫
                    (g.naturality u).inv.toNatTrans.app ((B.app a).toFunctor.obj k) :=
              twoFibreProduct_map_obj_iso_hom f g u.as ((Lapp a).obj k)
            have hnat :
                (θ.hom.as.app b).toNatTrans.app ((K.map u).toFunctor.obj k) ≫
                  𝟙 _ ≫ (g.app b).toFunctor.map ((B.naturality u).hom.toNatTrans.app k) ≫
                  𝟙 _ ≫ (g.naturality u).hom.toNatTrans.app ((B.app a).toFunctor.obj k) ≫ 𝟙 _ =
                (𝟙 _ ≫ (f.app b).toFunctor.map ((A.naturality u).hom.toNatTrans.app k) ≫
                  𝟙 _ ≫ (f.naturality u).hom.toNatTrans.app ((A.app a).toFunctor.obj k) ≫ 𝟙 _) ≫
                  (G.map u).toFunctor.map ((θ.hom.as.app a).toNatTrans.app k) :=
              congrArg (fun t => t.toNatTrans.app k) (θ.hom.as.naturality u)
            simp only [Category.id_comp, Category.comp_id, Category.assoc] at hnat
            change (f.app b).toFunctor.map ((A.naturality u).hom.toNatTrans.app k) ≫
                (((TauCeti.Stack.twoFiberProduct f g).map u).toFunctor.obj ((Lapp a).obj k)).iso.hom =
              (θ.hom.as.app b).toNatTrans.app ((K.map u).toFunctor.obj k) ≫
                (g.app b).toFunctor.map ((B.naturality u).hom.toNatTrans.app k)
            rw [hmap]
            refine (cancel_mono ((g.naturality u).hom.toNatTrans.app
              ((B.app a).toFunctor.obj k))).1 ?_
            erw [Category.assoc, Category.assoc, Category.assoc,
              Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id, Category.assoc]
            exact hnat.symm))
        (by
          intro k₁ k₂ φ
          apply CategoricalPullback.hom_ext
          · exact (A.naturality u).hom.toNatTrans.naturality φ
          · exact (B.naturality u).hom.toNatTrans.naturality φ)
    let L : K ⟶ TauCeti.Stack.twoFiberProduct f g :=
      { app b := (Lapp b).toCatHom
        naturality u := Cat.Hom.isoMk (Lnat u)
        naturality_naturality {a b u v} η := by
          obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
          obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
          simp only [PrelaxFunctor.map₂_id]
          ext k
          apply CategoricalPullback.hom_ext
          · change (A.app b).toFunctor.map (𝟙 _) ≫ (A.naturality u).hom.toNatTrans.app k =
              (A.naturality u).hom.toNatTrans.app k ≫ 𝟙 _
            simp
          · change (B.app b).toFunctor.map (𝟙 _) ≫ (B.naturality u).hom.toNatTrans.app k =
              (B.naturality u).hom.toNatTrans.app k ≫ 𝟙 _
            simp
        naturality_id a := by
          ext k
          have hA := congrArg (fun t => t.toNatTrans.app k) (A.naturality_id a)
          have hB := congrArg (fun t => t.toNatTrans.app k) (B.naturality_id a)
          apply CategoricalPullback.hom_ext
          · exact (congrArg ((A.naturality (𝟙 a)).hom.toNatTrans.app k ≫ ·)
              (twoFibreProductMapId_app f g a.as ((Lapp a).obj k)).1).trans hA
          · exact (congrArg ((B.naturality (𝟙 a)).hom.toNatTrans.app k ≫ ·)
              (twoFibreProductMapId_app f g a.as ((Lapp a).obj k)).2.1).trans hB
        naturality_comp {a b c} u v := by
          ext k
          have hA := congrArg (fun t => t.toNatTrans.app k) (A.naturality_comp u v)
          have hB := congrArg (fun t => t.toNatTrans.app k) (B.naturality_comp u v)
          apply CategoricalPullback.hom_ext
          · exact (congrArg ((A.naturality (u ≫ v)).hom.toNatTrans.app k ≫ ·)
              (twoFibreProductMapComp_app f g u.as v.as ((Lapp a).obj k)).1).trans hA
          · exact (congrArg ((B.naturality (u ≫ v)).hom.toNatTrans.app k ≫ ·)
              (twoFibreProductMapComp_app f g u.as v.as ((Lapp a).obj k)).2.1).trans hB }
    let eA : L ≫ TauCeti.Stack.twoFiberProduct.fst f g ≅ A :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
          (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
        (by
          intro a b u
          ext k
          change 𝟙 _ ≫ (A.naturality u).hom.toNatTrans.app k =
            (𝟙 _ ≫ (A.naturality u).hom.toNatTrans.app k ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
              (F.map u).toFunctor.map (𝟙 _)
          simp)
    let eB : L ≫ TauCeti.Stack.twoFiberProduct.snd f g ≅ B :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
          (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
        (by
          intro a b u
          ext k
          change 𝟙 _ ≫ (B.naturality u).hom.toNatTrans.app k =
            (𝟙 _ ≫ (B.naturality u).hom.toNatTrans.app k ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
              (H.map u).toFunctor.map (𝟙 _)
          simp)
    refine ⟨L, eA, eB, ?_⟩
    ext b k
    change (f.app b).toFunctor.map (𝟙 _) ≫ (θ.hom.as.app b).toNatTrans.app k =
      𝟙 _ ≫ (θ.hom.as.app b).toNatTrans.app k ≫ 𝟙 _ ≫ (g.app b).toFunctor.map (𝟙 _)
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
  · intro L L' μA μB hμ
    have hμ_app : ∀ (b : LocallyDiscrete Cᵒᵖ) (k : K.obj b),
        (f.app b).toFunctor.map ((μA.as.app b).toNatTrans.app k) ≫
            ((L'.app b).toFunctor.obj k).iso.hom =
          ((L.app b).toFunctor.obj k).iso.hom ≫
            (g.app b).toFunctor.map ((μB.as.app b).toNatTrans.app k) := by
      intro b k
      have h : (f.app b).toFunctor.map ((μA.as.app b).toNatTrans.app k) ≫
          𝟙 _ ≫ ((L'.app b).toFunctor.obj k).iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ ((L.app b).toFunctor.obj k).iso.hom ≫ 𝟙 _ ≫
            (g.app b).toFunctor.map ((μB.as.app b).toNatTrans.app k) :=
        congrArg (fun t => (t.as.app b).toNatTrans.app k) hμ
      simp only [Category.id_comp] at h
      erw [Category.comp_id] at h
      exact h
    let ν : L ⟶ L' :=
      ⟨{ app b := Cat.Hom₂.ofNatTrans
           { app k :=
               { fst := (μA.as.app b).toNatTrans.app k
                 snd := (μB.as.app b).toNatTrans.app k
                 w := hμ_app b k }
             naturality {k₁ k₂} φ := by
               apply CategoricalPullback.hom_ext
               · exact (μA.as.app b).toNatTrans.naturality φ
               · exact (μB.as.app b).toNatTrans.naturality φ }
         naturality {a b} u := by
           ext k
           have hA : (μA.as.app b).toNatTrans.app ((K.map u).toFunctor.obj k) ≫
               𝟙 _ ≫ ((L'.naturality u).hom.toNatTrans.app k).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
               (𝟙 _ ≫ ((L.naturality u).hom.toNatTrans.app k).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
                 (F.map u).toFunctor.map ((μA.as.app a).toNatTrans.app k) :=
             congrArg (fun t => t.toNatTrans.app k) (μA.as.naturality u)
           have hB : (μB.as.app b).toNatTrans.app ((K.map u).toFunctor.obj k) ≫
               𝟙 _ ≫ ((L'.naturality u).hom.toNatTrans.app k).snd ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
               (𝟙 _ ≫ ((L.naturality u).hom.toNatTrans.app k).snd ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
                 (H.map u).toFunctor.map ((μB.as.app a).toNatTrans.app k) :=
             congrArg (fun t => t.toNatTrans.app k) (μB.as.naturality u)
           simp only [Category.id_comp, Category.comp_id] at hA hB
           erw [Category.comp_id] at hA hB
           apply CategoricalPullback.hom_ext
           · exact hA
           · exact hB }⟩
    refine ⟨ν, ⟨?_, ?_⟩, ?_⟩
    · ext b k; rfl
    · ext b k; rfl
    · intro ν' ⟨hA, hB⟩
      ext b k
      have hA' : ((ν'.as.app b).toNatTrans.app k).fst = (μA.as.app b).toNatTrans.app k :=
        congrArg (fun t => (t.as.app b).toNatTrans.app k) hA
      have hB' : ((ν'.as.app b).toNatTrans.app k).snd = (μB.as.app b).toNatTrans.app k :=
        congrArg (fun t => (t.as.app b).toNatTrans.app k) hB
      apply CategoricalPullback.hom_ext
      · exact hA'
      · exact hB'


end

end HodgeAtoms.Stack
