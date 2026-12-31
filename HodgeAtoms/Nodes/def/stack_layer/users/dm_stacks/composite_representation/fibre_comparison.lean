module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.baseChangeToComp

/-! # Comparing the 2-fibre products of `f`, of `g` and of the composite `f ≫ g` -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w v₁ u₁

attribute [local instance] CategoryTheory.uliftCategory

section General

variable {D : Type u₁} [Category.{v₁} D]
  {A B C H : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v, w}}
  (f : A.StrongTrans B) (g : B.StrongTrans C) (t : H.StrongTrans C)



end General

variable {A B C : SchPseudofunctor.{u}} (f : A.StrongTrans B) (g : B.StrongTrans C)
  {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)

variable {Z : Scheme.{u}}


/-- The diagram chase behind `baseChangeToComp_restrict`, in two arbitrary categories. -/
theorem baseChangeToComp_chase {𝓑 𝓒 : Type (u + 1)} [Category.{u} 𝓑] [Category.{u} 𝓒]
    (G : 𝓑 ⥤ 𝓒) {x₀ x₁ x₂ x₃ : 𝓑} {y₁ y₂ y₃ w z : 𝓒} (a : x₀ ⟶ x₁) (β : x₁ ⟶ x₂) (κ : x₃ ≅ x₂)
    (n₁ : G.obj x₁ ⟶ y₁) (n₂ : G.obj x₂ ⟶ y₂) (m : y₁ ⟶ y₂) (i : y₂ ⟶ y₃) (μ : y₁ ⟶ y₃)
    (j : y₃ ⟶ z) (M : G.obj x₃ ⟶ w) (N : w ⟶ z) (hμ : μ = m ≫ i)
    (hw : G.map κ.hom ≫ n₂ ≫ i ≫ j = M ≫ N) (hg : G.map β ≫ n₂ = n₁ ≫ m) :
    (G.map a ≫ n₁) ≫ μ ≫ j = (G.map (a ≫ β ≫ κ.inv) ≫ M) ≫ N := by
  subst hμ
  calc (G.map a ≫ n₁) ≫ (m ≫ i) ≫ j = G.map a ≫ (n₁ ≫ m) ≫ i ≫ j := by simp
    _ = G.map a ≫ (G.map β ≫ n₂) ≫ i ≫ j := by rw [hg]
    _ = G.map a ≫ G.map β ≫ G.map κ.inv ≫ G.map κ.hom ≫ n₂ ≫ i ≫ j := by
      have hκ : G.map κ.inv ≫ G.map κ.hom = 𝟙 _ := by
        rw [← G.map_comp, κ.inv_hom_id, G.map_id]
      rw [reassoc_of% hκ, Category.assoc]
    _ = G.map a ≫ G.map β ≫ G.map κ.inv ≫ M ≫ N := by rw [hw]
    _ = (G.map (a ≫ β ≫ κ.inv) ≫ M) ≫ N := by simp

/-- `baseChangeToComp` commutes with restriction up to isomorphism. -/
theorem baseChangeToComp_restrict
    (c₀ : CategoricalPullback (g.app ⟨op Z⟩).toFunctor (t.app ⟨op Z⟩).toFunctor)
    {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
    (d : CategoricalPullback (f.app ⟨b⟩).toFunctor ((pointTrans B Z c₀.fst).app ⟨b⟩).toFunctor) :
    Nonempty (baseChangeToComp f g t c₀ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f (pointTrans B Z c₀.fst) v).obj d) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t v).obj (baseChangeToComp f g t c₀ d)) := by
  let s : op Z ⟶ b := (pt (yoneda.obj Z) (T := b.unop) d.snd).op
  let w := pointTrans B Z c₀.fst
  let G := (g.app ⟨b'⟩).toFunctor
  let cs := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t s).obj c₀
  let mc := (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} g t s v (s ≫ v) rfl).app c₀
  let κ := (Cat.Hom.toNatIso (B.mapComp s.toLoc v.toLoc)).app c₀.fst
  have hd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f w v).obj d).iso.hom =
      (f.naturality v.toLoc).hom.toNatTrans.app d.fst ≫
        (B.map v.toLoc).toFunctor.map d.iso.hom ≫ κ.inv :=
    (twoFibreProduct_map_obj_iso_hom.{u, u + 1} f w v d).trans
      (congrArg (_ ≫ _ ≫ ·) (pointTrans_naturality_inv_app B Z c₀.fst v.toLoc d.snd))
  have hy : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t v).obj (baseChangeToComp f g t c₀ d)).iso.hom =
      (G.map ((f.naturality v.toLoc).hom.toNatTrans.app d.fst) ≫
          (g.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj d.fst)) ≫
        (C.map v.toLoc).toFunctor.map ((g.app ⟨b⟩).toFunctor.map d.iso.hom ≫ cs.iso.hom) ≫
          (t.naturality v.toLoc).inv.toNatTrans.app cs.snd := by
    refine (twoFibreProduct_map_obj_iso_hom.{u, u + 1} (f.vcomp g) t v (baseChangeToComp f g t c₀ d)).trans ?_
    have hn := Pseudofunctor.StrongTrans.comp_naturality_hom_app (F := A) (G := B) (H := C)
      f g v.toLoc d.fst
    exact congrArg (· ≫ _) hn
  have hcs : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj cs).iso.hom =
      (g.naturality v.toLoc).hom.toNatTrans.app cs.fst ≫
        (C.map v.toLoc).toFunctor.map cs.iso.hom ≫
          (t.naturality v.toLoc).inv.toNatTrans.app cs.snd :=
    twoFibreProduct_map_obj_iso_hom.{u, u + 1} g t v cs
  have hfst : mc.hom.fst = κ.hom := (twoFibreProductMapComp_app.{u, u + 1} g t s v c₀).1
  have hw : G.map κ.hom ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj cs).iso.hom =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (s ≫ v)).obj c₀).iso.hom ≫
        (t.app ⟨b'⟩).toFunctor.map mc.hom.snd := by
    rw [← hfst]
    exact mc.hom.w
  have hg : G.map ((B.map v.toLoc).toFunctor.map d.iso.hom) ≫
        (g.naturality v.toLoc).hom.toNatTrans.app cs.fst =
      (g.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj d.fst) ≫
        (C.map v.toLoc).toFunctor.map ((g.app ⟨b⟩).toFunctor.map d.iso.hom) :=
    (g.naturality v.toLoc).hom.toNatTrans.naturality d.iso.hom
  refine ⟨CategoricalPullback.mkIso (Iso.refl _)
    ((CategoricalPullback.π₂ _ _).mapIso mc) ?_⟩
  change ((f.vcomp g).app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t v).obj (baseChangeToComp f g t c₀ d)).iso.hom =
    (G.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f w v).obj d).iso.hom ≫
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (s ≫ v)).obj c₀).iso.hom) ≫
        (t.app ⟨b'⟩).toFunctor.map mc.hom.snd
  rw [CategoryTheory.Functor.map_id, Category.id_comp, hy, hd]
  exact baseChangeToComp_chase G _ _ κ _ _ _ _ _ _ _ _ ((C.map v.toLoc).toFunctor.map_comp _ _)
    ((congrArg (G.map κ.hom ≫ ·) hcs).symm.trans hw) hg

end HodgeAtoms.Stack
