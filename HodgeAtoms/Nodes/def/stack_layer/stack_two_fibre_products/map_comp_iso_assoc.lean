module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v' u' v u

/-- Associativity coherence for the composition comparisons of a `2`-fibre product of
pseudofunctors: the two identifications of the pullback of `w` along `fgh` with the successive
pullbacks along `f`, `g` and `h` agree. This is the associativity law of the pseudofunctor
`TauCeti.Stack.twoFiberProduct α β`, read through its composition comparisons
`TauCeti.Stack.twoFiberProduct.mapCompIso`. -/
@[blueprint "def.stack_layer.stack_two_fibre_products.map_comp_iso_assoc"]
theorem twoFiberProduct_mapCompIso_assoc {C : Type u} [Category.{v} C]
    {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
    (α : F ⟶ H) (β : G ⟶ H) {X₀ X₁ X₂ X₃ : Cᵒᵖ} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃)
    (fg : X₀ ⟶ X₂) (gh : X₁ ⟶ X₃) (fgh : X₀ ⟶ X₃)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (w : (TauCeti.Stack.twoFiberProduct α β).obj (.mk X₀)) :
    ((TauCeti.Stack.twoFiberProduct.mapCompIso α β fg h fgh hfgh).app w).hom ≫
        (TauCeti.Stack.twoFiberProduct.map α β h).map
          (((TauCeti.Stack.twoFiberProduct.mapCompIso α β f g fg hfg).app w).hom) =
      ((TauCeti.Stack.twoFiberProduct.mapCompIso α β f gh fgh hfgh').app w).hom ≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso α β g h gh hgh).app
          ((TauCeti.Stack.twoFiberProduct.map α β f).obj w)).hom := by
  have hmc : ∀ {Y₀ Y₁ Y₂ : Cᵒᵖ} (a : Y₀ ⟶ Y₁) (b : Y₁ ⟶ Y₂) (ab : Y₀ ⟶ Y₂)
      (hab : a ≫ b = ab) (x : TauCeti.Stack.twoFiberProduct.Fiber α β Y₀),
      (((TauCeti.Stack.twoFiberProduct α β).mapComp' a.toLoc b.toLoc ab.toLoc
        (congrArg Quiver.Hom.toLoc hab)).hom.toNatTrans.app x) =
        ((TauCeti.Stack.twoFiberProduct.mapCompIso α β a b ab hab).app x).hom := by
    intro Y₀ Y₁ Y₂ a b ab hab x
    subst hab
    change (((TauCeti.Stack.twoFiberProduct α β).mapComp' a.toLoc b.toLoc _ rfl).hom.toNatTrans.app x) =
      ((TauCeti.Stack.twoFiberProduct.mapCompIso α β a b (a ≫ b) rfl).app x).hom
    rw [CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp]
    apply CategoryTheory.Limits.CategoricalPullback.hom_ext
    · rw [← CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp,
        TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_fst α β a.toLoc b.toLoc
          (a.toLoc ≫ b.toLoc) rfl x]
      show _ = (((TauCeti.Stack.twoFiberProduct.mapCompIso α β a b (a ≫ b) rfl).hom.app x).fst)
      rw [TauCeti.Stack.twoFiberProduct.mapCompIso_hom_app_fst α β a b (a ≫ b) rfl x]
      rfl
    · rw [← CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp,
        TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_snd α β a.toLoc b.toLoc
          (a.toLoc ≫ b.toLoc) rfl x]
      show _ = (((TauCeti.Stack.twoFiberProduct.mapCompIso α β a b (a ≫ b) rfl).hom.app x).snd)
      rw [TauCeti.Stack.twoFiberProduct.mapCompIso_hom_app_snd α β a b (a ≫ b) rfl x]
      rfl
  rw [← hmc fg h fgh hfgh w, ← hmc f g fg hfg w, ← hmc f gh fgh hfgh' w,
    ← hmc g h gh hgh ((TauCeti.Stack.twoFiberProduct.map α β f).obj w)]
  exact Pseudofunctor.mapComp'_hom_app_comp_map_mapComp'_hom_app
    (TauCeti.Stack.twoFiberProduct α β) f.toLoc g.toLoc h.toLoc fg.toLoc gh.toLoc fgh.toLoc
    (congrArg Quiver.Hom.toLoc hfg) (congrArg Quiver.Hom.toLoc hgh)
    (congrArg Quiver.Hom.toLoc hfgh) (congrArg Quiver.Hom.toLoc hfgh') w

end HodgeAtoms.Stack
