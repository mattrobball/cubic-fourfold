module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- The universal fixing comparison specializes to the one from the
point section on the fixed factor. This applies to either action face. -/
theorem bigJFixed_fixing_section {Q W U P Z M : SchPseudofunctor.{0}}
    (π : W ⟶ Q) (r : U ⟶ P) (l : W ⟶ U) (w : Q ⟶ P)
    (v : l ≫ r ≅ π ≫ w)
    (s : Q ⟶ W) (t : P ⟶ U) (us : s ≫ π ≅ 𝟙 Q) (ut : t ≫ r ≅ 𝟙 P)
    (e : s ≫ l ≅ w ≫ t)
    (he : ∀ V x, cellAt v.hom V (F(s,V).obj x) ≫ F(w,V).map (cellAt us.hom V x) =
      F(r,V).map (cellAt e.hom V x) ≫ cellAt ut.hom V (F(w,V).obj x))
    (h : U ⟶ Z) (i : P ⟶ M) {τ : Q ⟶ M} (c : w ≫ i ≅ τ)
    (p : Z ⟶ M) (b : r ≫ i ≅ h ≫ p) :
    let d := (α_ l r i).symm ≪≫ whiskerRightIso v i ≪≫ (α_ π w i) ≪≫ whiskerLeftIso π c
    let a := (α_ t r i).symm ≪≫ whiskerRightIso ut i ≪≫ (λ_ i)
    let f := (α_ s π τ).symm ≪≫ whiskerRightIso us τ ≪≫ (λ_ τ)
    let E := (α_ s l h).symm ≪≫ whiskerRightIso e h ≪≫ (α_ w t h)
    let ep := (α_ l h p) ≪≫ whiskerLeftIso l b.symm ≪≫ d
    let bp := (α_ t h p) ≪≫ whiskerLeftIso t b.symm ≪≫ a
    let jp := whiskerRightIso (Iso.refl (w ≫ t ≫ h)) p ≪≫
      (α_ w (t ≫ h) p) ≪≫ whiskerLeftIso w bp ≪≫ c
    whiskerRightIso E p ≪≫ jp = (α_ s (l ≫ h) p) ≪≫ whiskerLeftIso s ep ≪≫ f := by
  intro d a f E ep bp jp
  apply Iso.ext
  ext V x
  let y := F(s,V).obj x
  let z := F(w,V).obj x
  have hb : F(p,V).map (F(h,V).map (cellAt e.hom V x)) ≫ cellAt b.inv V (F(t,V).obj z) =
      cellAt b.inv V (F(l,V).obj y) ≫ F(i,V).map (F(r,V).map (cellAt e.hom V x)) :=
    (b.inv.as.app V).toNatTrans.naturality (cellAt e.hom V x)
  have hc : F(i,V).map (F(w,V).map (cellAt us.hom V x)) ≫ cellAt c.hom V x =
      cellAt c.hom V (F(π,V).obj y) ≫ F(τ,V).map (cellAt us.hom V x) :=
    (c.hom.as.app V).toNatTrans.naturality (cellAt us.hom V x)
  have ht : F(i,V).map (cellAt v.hom V y) ≫ F(i,V).map (F(w,V).map (cellAt us.hom V x)) =
      F(i,V).map (F(r,V).map (cellAt e.hom V x)) ≫ F(i,V).map (cellAt ut.hom V z) := by
    erw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,he]
    rfl
  change F(p,V).map (𝟙 _ ≫ F(h,V).map (cellAt e.hom V x) ≫ 𝟙 _) ≫
    F(p,V).map (𝟙 _) ≫ 𝟙 _ ≫ (𝟙 _ ≫ cellAt b.inv V (F(t,V).obj z) ≫
      𝟙 _ ≫ F(i,V).map (cellAt ut.hom V z) ≫ 𝟙 _) ≫ cellAt c.hom V x =
    𝟙 _ ≫ (𝟙 _ ≫ cellAt b.inv V (F(l,V).obj y) ≫ 𝟙 _ ≫ F(i,V).map (cellAt v.hom V y) ≫
      𝟙 _ ≫ cellAt c.hom V (F(π,V).obj y)) ≫ 𝟙 _ ≫ F(τ,V).map (cellAt us.hom V x) ≫ 𝟙 _
  simp only [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id,Category.assoc]
  erw [Category.comp_id,Category.id_comp,Category.assoc,Category.assoc]
  erw [← Category.assoc,hb,Category.assoc,
    ← Category.assoc (F(i,V).map (F(r,V).map (cellAt e.hom V x))),← ht,Category.assoc,hc]
  rfl

end HodgeAtoms.Stack
