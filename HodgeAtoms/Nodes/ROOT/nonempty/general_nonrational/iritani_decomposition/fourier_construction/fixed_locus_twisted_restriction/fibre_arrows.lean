module
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.HomCongr

public section
open CategoryTheory Limits
namespace HodgeAtoms

/-- Arrows in a pullback over a discrete chart are exactly the lifts
of the comparison arrow on the slice. The two squares compare a full
substack with the original stack and its presentation on the slice. -/
theorem bigJFixed_fibre_arrows {B Z D M C N U : Type*}
    [Category* B] [Category* Z] [Category* D] [Category* M]
    [Category* C] [Category* N] [Category* U] [Quiver.IsThin U]
    (q : B ⥤ Z) (p : U ⥤ Z) (j : B ⥤ D) [j.Full] [j.Faithful]
    (i : Z ⥤ M) [i.Faithful] (g : D ⥤ M) (e : j ⋙ g ≅ q ⋙ i)
    (J : C ⥤ D) [J.Full] [J.Faithful] (K : N ⥤ M) [K.Faithful]
    (F : C ⥤ N) (η : F ⋙ K ≅ J ⋙ g)
    (x y : CategoricalPullback q p) (r : x.snd ⟶ y.snd)
    (a b : C) (u : J.obj a ≅ j.obj x.fst) (v : J.obj b ≅ j.obj y.fst)
    (l : F.obj a ⟶ F.obj b)
    (hl : K.map l ≫ η.hom.app b ≫ g.map v.hom ≫ e.hom.app y.fst ≫ i.map y.iso.hom =
      η.hom.app a ≫ g.map u.hom ≫ e.hom.app x.fst ≫ i.map x.iso.hom ≫ i.map (p.map r)) :
    Nonempty ((x ⟶ y) ≃ {h : a ⟶ b // F.map h = l}) := by
  let A : (a ⟶ b) ≃ (x.fst ⟶ y.fst) :=
    ((Functor.FullyFaithful.ofFullyFaithful J).homEquiv.trans (u.homCongr v)).trans
      (Functor.FullyFaithful.ofFullyFaithful j).homEquiv.symm
  have sq (h : a ⟶ b) : J.map h ≫ v.hom = u.hom ≫ j.map (A h) := by
    simp [A]
  have iff (h : a ⟶ b) : F.map h = l ↔ q.map (A h) ≫ y.iso.hom = x.iso.hom ≫ p.map r := by
    rw [← K.map_injective.eq_iff,← cancel_mono (η.hom.app b ≫ g.map v.hom ≫
      e.hom.app y.fst ≫ i.map y.iso.hom),hl]
    have h₁ : K.map (F.map h) ≫ η.hom.app b = η.hom.app a ≫ g.map (J.map h) :=
      η.hom.naturality h
    have h₂ : g.map (j.map (A h)) ≫ e.hom.app y.fst = e.hom.app x.fst ≫ i.map (q.map (A h)) :=
      e.hom.naturality (A h)
    rw [← Category.assoc,h₁,Category.assoc,← Category.assoc (g.map _),← g.map_comp,
      sq,g.map_comp,Category.assoc,← Category.assoc (g.map (j.map _)),h₂,
      Category.assoc,cancel_epi,cancel_epi,cancel_epi,← i.map_comp,← i.map_comp,
      i.map_injective.eq_iff]
  let L : {h : a ⟶ b // F.map h = l} → (x ⟶ y) := fun h =>
    ⟨A h.1,r,(iff h.1).mp h.2⟩
  suffices Function.Bijective L from ⟨(Equiv.ofBijective L this).symm⟩
  constructor
  · intro h k eq
    exact Subtype.ext (A.injective (congrArg (fun f : x ⟶ y => f.fst) eq))
  · intro h
    refine ⟨⟨A.symm h.fst,(iff _).mpr ?_⟩,?_⟩
    · rw [A.apply_symm_apply,← Subsingleton.elim h.snd r]
      exact h.w
    · exact CategoricalPullback.hom_ext (A.apply_symm_apply h.fst) (Subsingleton.elim _ _)
end HodgeAtoms
