module
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_turn
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_whisker
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- Check a presentation diagram after restricting its source along
one comparison of charts, assuming coherence on the smaller chart. -/
theorem bigJFixed_chart_walk_restrict {B : Type*} [Bicategory B] {U V W W' Y X S T : B}
    (k : V ⟶ U) (l : W' ⟶ W) (p : U ⟶ W) (q : V ⟶ W')
    (a : U ⟶ X) (b : V ⟶ Y) (r : W ⟶ S) (t : W' ⟶ T)
    (g : Y ⟶ X) (h : T ⟶ S) (f : X ⟶ S) (j : Y ⟶ T)
    (e : g ≫ f ≅ j ≫ h) (A : p ≫ r ≅ a ≫ f) (C : q ≫ t ≅ b ≫ j)
    (s : k ≫ a ≅ b ≫ g) (z : l ≫ r ≅ t ≫ h) (d : q ≫ l ≅ k ≫ p)
    {V' : B} (w : V' ⟶ V) {k' : V' ⟶ U} {q' : V' ⟶ W'} {b' : V' ⟶ Y}
    (D : w ≫ k ≅ k') (T' : w ≫ b ≅ b') (Q : w ≫ q ≅ q')
    (s' : k' ≫ a ≅ b' ≫ g) (C' : q' ≫ t ≅ b' ≫ j) (d' : q' ≫ l ≅ k' ≫ p)
    (hs : (α_ w k a) ≪≫ whiskerLeftIso w s ≪≫ (α_ w b g).symm ≪≫
      whiskerRightIso T' g = whiskerRightIso D a ≪≫ s')
    (hC : (α_ w q t) ≪≫ whiskerLeftIso w C ≪≫ (α_ w b j).symm ≪≫
      whiskerRightIso T' j = whiskerRightIso Q t ≪≫ C')
    (hd : (α_ w k p) ≪≫ whiskerLeftIso w d.symm ≪≫ (α_ w q l).symm ≪≫
      whiskerRightIso Q l = whiskerRightIso D p ≪≫ d'.symm)
    (h' : k' ◁ A.hom ≫ ((α_ k' a f).inv ≫ s'.hom ▷ f ≫ (α_ b' g f).hom) ≫
      b' ◁ e.hom ≫ ((α_ b' j h).inv ≫ C'.inv ▷ h ≫ (α_ q' t h).hom) ≫ q' ◁ z.inv =
      (α_ k' p r).inv ≫ d'.inv ▷ r ≫ (α_ q' l r).hom) :
    w ◁ (k ◁ A.hom ≫ ((α_ k a f).inv ≫ s.hom ▷ f ≫ (α_ b g f).hom) ≫
      b ◁ e.hom ≫ ((α_ b j h).inv ≫ C.inv ▷ h ≫ (α_ q t h).hom) ≫ q ◁ z.inv) =
      w ◁ ((α_ k p r).inv ≫ d.inv ▷ r ≫ (α_ q l r).hom) := by
  have hC' : (α_ w b j) ≪≫ whiskerLeftIso w C.symm ≪≫ (α_ w q t).symm ≪≫
      whiskerRightIso Q t = whiskerRightIso T' j ≪≫ C'.symm := by
    apply Iso.ext
    have hh := congrArg Iso.hom hC
    apply (cancel_mono C'.hom).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at hh ⊢
    rw [← hh]
    simp
  have h₁ := bigJFixed_restrict_whisker w D A
  have h₂ := bigJFixed_restrict_turn w D T' a g f s s' hs
  have h₃ := bigJFixed_restrict_whisker w T' e
  have h₄ := bigJFixed_restrict_turn w T' Q j t h C.symm C'.symm hC'
  have h₅ := bigJFixed_restrict_whisker w Q z.symm
  have h₆ := bigJFixed_restrict_turn w D Q p l r d.symm d'.symm hd
  simp only [Iso.symm_hom] at h₄ h₅ h₆
  apply (cancel_mono ((α_ w q (l ≫ r)).inv ≫ Q.hom ▷ (l ≫ r))).mp
  rw [h₆, ← h']
  rw [whiskerLeft_comp, Category.assoc, whiskerLeft_comp w _ (_ ≫ _ ≫ _),
    Category.assoc, whiskerLeft_comp w (b ◁ _), Category.assoc,
    whiskerLeft_comp w _ (q ◁ _), Category.assoc, h₅, ← Category.assoc _ ((α_ w q _).inv ≫ _),
    h₄, Category.assoc, ← Category.assoc _ ((α_ w b _).inv ≫ _), h₃,
    Category.assoc, ← Category.assoc _ ((α_ w b _).inv ≫ _), h₂,
    Category.assoc, ← Category.assoc _ ((α_ w k _).inv ≫ _), h₁, Category.assoc]

end HodgeAtoms.Stack
