module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_lift
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- An isomorphism identifying two ideals induces an isomorphism of graded spectra. -/
theorem coneSpecialization_gradedIso {R S : CommRingCat.{0}} (e : R ≅ S)
    (I : Ideal R) (J : Ideal S) (eq : I.map e.hom.hom = J)
    (h : I ≤ J.comap e.hom.hom) :
    Function.Bijective (Ideal.AssociatedGraded.map e.hom.hom h) := by
  have inv : J ≤ I.comap e.inv.hom := by
    rw [← Ideal.map_le_iff_le_comap, ← eq, Ideal.map_map]
    change I.map (e.hom ≫ e.inv).hom ≤ I
    rw [e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  have comp {A B : CommRingCat.{0}} (a : A ⟶ B) (b : B ⟶ A) (ab : a ≫ b = 𝟙 A)
      {K : Ideal A} {L : Ideal B} (ha : K ≤ L.comap a.hom) (hb : L ≤ K.comap b.hom) :
      Function.LeftInverse (Ideal.AssociatedGraded.map b.hom hb)
        (Ideal.AssociatedGraded.map a.hom ha) := by
    have he : b.hom.comp a.hom = RingHom.id _ := by
      change (a ≫ b).hom = _
      rw [ab, CommRingCat.hom_id]
    intro x
    change ((Ideal.AssociatedGraded.map b.hom hb).comp (Ideal.AssociatedGraded.map a.hom ha)) x = x
    have hh : K ≤ K.comap (b.hom.comp a.hom) := fun _ hx => hb (ha hx)
    rw [Ideal.AssociatedGraded.map_comp _ _ hb ha hh]
    generalize b.hom.comp a.hom = d at hh he ⊢
    subst d
    rw [Ideal.AssociatedGraded.map_id, RingHom.id_apply]
  exact ⟨(comp _ _ e.hom_inv_id h inv).injective, (comp _ _ e.inv_hom_id inv h).surjective⟩

end HodgeAtoms.Stack
