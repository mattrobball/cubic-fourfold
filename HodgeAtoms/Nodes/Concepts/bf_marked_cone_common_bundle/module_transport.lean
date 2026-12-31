module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Equivalence

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w u v u' v' r

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of modules along a dense site equivalence is an equivalence
when the structure presheaf is identified with the restriction of the given
one by an isomorphism. -/
theorem modulePushforward_isEquivalence_of_ring_eq
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (b : C ⥤ D) [b.IsEquivalence] [b.IsDenseSubsite J K]
    (S : Sheaf J RingCat.{r}) (R : Sheaf K RingCat.{r})
    (a : S.obj ≅ b.op ⋙ R.obj) :
    (SheafOfModules.pushforward.{w} (F := b) (R := R) (S := S)
      ⟨a.hom⟩).IsEquivalence := by
  let e := b.asEquivalence
  have : e.symm.inverse.IsDenseSubsite J K := inferInstanceAs (b.IsDenseSubsite J K)
  have : e.inverse.IsDenseSubsite K J := inferInstanceAs (e.symm.functor.IsDenseSubsite K J)
  let φ : S ⟶ (e.functor.sheafPushforwardContinuous RingCat.{r} J K).obj R :=
    ⟨a.hom⟩
  let ψ : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{r} K J).obj S :=
    ⟨Functor.whiskerRight (NatTrans.op e.counit) R.obj ≫
      e.inverse.op.whiskerLeft a.inv⟩
  have h₁ : Functor.whiskerRight (NatTrans.op e.counit) R.obj =
      ψ.hom ≫ e.inverse.op.whiskerLeft φ.hom := by
    refine NatTrans.ext (funext fun y => ?_)
    change R.obj.map (e.counit.app y.unop).op =
      R.obj.map (e.counit.app y.unop).op ≫
        a.inv.app (op (e.inverse.obj y.unop)) ≫
        a.hom.app (op (e.inverse.obj y.unop))
    rw [a.inv_hom_id_app]
    exact (Category.comp_id _).symm
  have h₂ : φ.hom ≫ e.functor.op.whiskerLeft ψ.hom ≫
      Functor.whiskerRight (NatTrans.op e.unit) S.obj = 𝟙 S.obj := by
    refine NatTrans.ext (funext fun x => ?_)
    change a.hom.app x ≫ R.obj.map (e.counit.app (e.functor.obj x.unop)).op ≫
        a.inv.app (op (e.inverse.obj (e.functor.obj x.unop))) ≫
        S.obj.map (e.unit.app x.unop).op = 𝟙 (S.obj.obj x)
    calc a.hom.app x ≫ R.obj.map (e.counit.app (e.functor.obj x.unop)).op ≫
            a.inv.app (op (e.inverse.obj (e.functor.obj x.unop))) ≫
            S.obj.map (e.unit.app x.unop).op
        = a.hom.app x ≫ R.obj.map (e.counit.app (e.functor.obj x.unop)).op ≫
            R.obj.map (e.functor.map (e.unit.app x.unop)).op ≫ a.inv.app x := by
          have hn : (b.op ⋙ R.obj).map (e.unit.app x.unop).op ≫ a.inv.app x =
              a.inv.app (op (e.inverse.obj (e.functor.obj x.unop))) ≫
                S.obj.map (e.unit.app x.unop).op :=
            a.inv.naturality (e.unit.app x.unop).op
          simp only [← hn, Functor.comp_map, Functor.op_map]
          rfl
      _ = a.hom.app x ≫ a.inv.app x := by
          rw [← Category.assoc (R.obj.map (e.counit.app (e.functor.obj x.unop)).op)
            (R.obj.map (e.functor.map (e.unit.app x.unop)).op) (a.inv.app x),
            ← R.obj.map_comp, ← op_comp]
          erw [e.functor_unit_comp]
          simp
      _ = 𝟙 (S.obj.obj x) := a.hom_inv_id_app x
  exact (SheafOfModules.pushforwardPushforwardEquivalence.{w} e
    (S := S) (R := R) φ ψ h₁ h₂).isEquivalence_functor

end HodgeAtoms.Stack
