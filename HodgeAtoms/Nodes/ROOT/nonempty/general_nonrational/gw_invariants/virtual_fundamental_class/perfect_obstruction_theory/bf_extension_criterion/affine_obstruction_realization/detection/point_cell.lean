module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_square_cells

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" f:max g:max => TauCeti.Stack.twoFiberProduct.fst.{u+1,u} f g
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" f:max g:max => TauCeti.Stack.twoFiberProduct.snd.{u+1,u} f g

/-- Specify the cell of a lifting problem by prescribing a point of its
base change and identifications of its projections. -/
theorem affineObstruction_point_cell
    {X S : StackInGroupoids.{u}} {U T : Scheme.{u}}
    (i : U ⟶ T) (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ S.toSchPseudofunctor) (a : Rep U ⟶ X.toSchPseudofunctor)
    (r : Rep U ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} f g)
    (l : r ≫ Fst f g ≅ a) (b : r ≫ Snd f g ≅ schemeStackMap i) :
    ∃ γ : a ≫ f ≅ schemeStackMap i ≫ g,
      Nonempty ((squareZeroBaseChangedPoint i f a g γ).1 ≅ r) := by
  let γ := Bicategory.whiskerRightIso l.symm f ≪≫ (α_ r (Fst f g) f) ≪≫
    Bicategory.whiskerLeftIso r (twoFibreProductComm.{u,u+1} f g) ≪≫
    (α_ r (Snd f g) g).symm ≪≫ Bicategory.whiskerRightIso b g
  let t := squareZeroBaseChangedPoint i f a g γ
  have h := squareZeroBaseChangedPoint_comm i f a g γ
  refine ⟨γ, ?_⟩
  obtain ⟨ν, -, -⟩ := exists_iso_of_whiskerRight_isos (𝓑 := SchPseudofunctor.{u})
    (comm := twoFibreProductComm.{u,u+1} f g)
    (μA := t.2.1 ≪≫ l.symm) (μB := t.2.2 ≪≫ b.symm)
    (twoFibreProduct_universal.{u,u+1,u,u+1} (C := Scheme.{u}) f g (Rep U)).2 (by
      have hb : b.inv ▷ g ≫ b.hom ▷ g = 𝟙 _ := by
        rw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight]
      apply (cancel_mono (Bicategory.whiskerRightIso b g).hom).mp
      have hl : (t.2.1 ≪≫ l.symm).hom ▷ f = t.2.1.hom ▷ f ≫ l.inv ▷ f := by
        exact Bicategory.comp_whiskerRight _ _ _
      have hr : (t.2.2 ≪≫ b.symm).hom ▷ g = t.2.2.hom ▷ g ≫ b.inv ▷ g := by
        exact Bicategory.comp_whiskerRight _ _ _
      simp only [Bicategory.whiskerRightIso_hom, Category.assoc]
      erw [hl, hr, Category.assoc, Category.assoc, hb, Category.comp_id]
      simpa only [γ, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerLeftIso_hom, Category.assoc] using! h)
  exact ⟨ν⟩

/-- Recover the comparison over the base from a section and its two coordinates. -/
theorem affineObstruction_section_cell {U S T : SchPseudofunctor.{u}}
    (q : U ⟶ S) (p a : T ⟶ U)
    (x : T ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} q (p ≫ q))
    (l : x ≫ Fst q (p ≫ q) ≅ a) (r : x ≫ Snd q (p ≫ q) ≅ 𝟙 T) :
    ∃ εq : a ≫ q ≅ p ≫ q, l.hom ▷ q ≫ (εq ≪≫ (λ_ (p ≫ q)).symm).hom =
      (α_ x (Fst q (p ≫ q)) q).hom ≫ x ◁ (twoFibreProductComm.{u,u+1} q (p ≫ q)).hom ≫
        (α_ x (Snd q (p ≫ q)) (p ≫ q)).inv ≫ r.hom ▷ (p ≫ q) := by
  let e := (α_ x (Fst q (p ≫ q)) q) ≪≫
    Bicategory.whiskerLeftIso x (twoFibreProductComm.{u,u+1} q (p ≫ q)) ≪≫
    (α_ x (Snd q (p ≫ q)) (p ≫ q)).symm ≪≫ Bicategory.whiskerRightIso r (p ≫ q)
  refine ⟨(Bicategory.whiskerRightIso l q).symm ≪≫ e ≪≫ (λ_ (p ≫ q)), ?_⟩
  change (Bicategory.whiskerRightIso l q).hom ≫ _ = e.hom
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
